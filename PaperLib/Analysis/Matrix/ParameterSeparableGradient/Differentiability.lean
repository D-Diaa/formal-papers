module

public import PaperLib.Analysis.Matrix.ParameterSeparableGradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Parameter-Separable Matrix Models: Differentiability, Conjugation Symmetry, and Optimality

Companion module to `PaperLib.Analysis.Matrix.ParameterSeparableGradient.Basic` establishing
Fréchet derivatives, real Frobenius gradients, conjugation symmetry and realness of complex
gradient integrals, first-order optimality at local minimizers, and concrete non-vacuity and
sharpness witnesses.

## Main declarations

* `Matrix.hasFDerivAt_paramSepSqError`, `Matrix.hasFDerivAt_paramSepRealSqError`,
  `Matrix.hasGradientAt_paramSepRealSqError_A/B/C`: Fréchet derivatives and Frobenius gradients.
* `Matrix.IsConjSymmetricParamSep`: conjugation symmetry on `[InvolutiveStar P]` (`[TrivialStar P]`
  and `Measure.prod` constructors) and realness of complex gradient integrals.
* `Matrix.integral_gradC/B/A_eq_zero_of_isLocalMin`,
  `Matrix.re_integral_gradC/B/A_eq_zero_of_isLocalMin_real`,
  `Matrix.integral_gradC/B/A_eq_zero_of_isLocalMin_real_of_conjSymmetric`: first-order optimality
  and interpolatory integral conditions at local minimizers.
* `Matrix.paramSep_nonvacuity_dirac_witness`, `Matrix.paramSep_not_admissible_zero_witness`:
  concrete `Fin 2` witness on `μ = δ_I + δ_{-I}` and admissibility-failure witness.
-/

@[expose] public section
noncomputable section
open MeasureTheory Topology Filter
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius
namespace Matrix

private theorem sum_re_inner_single {ι m n : Type*} [DecidableEq ι] [Fintype ι] [Fintype m]
    [Fintype n] (G : ι → Matrix m n ℂ) (i : ι) (Δ : Matrix m n ℂ) :
    ∑ i', Complex.re ⟪G i', Pi.single (M := fun _ ↦ Matrix m n ℂ) i Δ i'⟫_ℂ =
      Complex.re ⟪G i, Δ⟫_ℂ := by
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
    (fun h ↦ (h (Finset.mem_univ i)).elim), Pi.single_eq_same]

private theorem sum_real_inner_single {ι m n : Type*} [DecidableEq ι] [Fintype ι] [Fintype m]
    [Fintype n] (G : ι → Matrix m n ℝ) (i : ι) (Δ : Matrix m n ℝ) :
    ∑ i', ⟪G i', Pi.single (M := fun _ ↦ Matrix m n ℝ) i Δ i'⟫_ℝ = ⟪G i, Δ⟫_ℝ := by
  rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Pi.single_eq_of_ne h])
    (fun h ↦ (h (Finset.mem_univ i)).elim), Pi.single_eq_same]

/-! ### Section 6: Fréchet Derivatives and Real Gradients -/
section Calculus

/-- Local Frobenius topology instance for `Matrix m n α`. -/
local instance (priority := 2000) frobeniusTopCalculus {m n α : Type*} [Fintype m]
    [Fintype n] [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := α)).toUniformSpace.toTopologicalSpace

variable {P ιA ιB ιC r nIn nOut : Type*} [Fintype ιA] [Fintype ιB] [Fintype ιC]
  [Fintype r] [Fintype nIn] [Fintype nOut]

/-- Real scalar multiplication pulls out of the right argument of `Complex.re ⟪G, X⟫_ℂ`. -/
theorem re_inner_real_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (G X : Matrix m n ℂ) : Complex.re ⟪G, c • X⟫_ℂ = c * Complex.re ⟪G, X⟫_ℂ := by
  rw [frobenius_inner_eq_sum_conj_mul, frobenius_inner_eq_sum_conj_mul]
  simp [Complex.real_smul, Finset.mul_sum, mul_left_comm]

/-- Real scalar multiplication pulls out of the left argument of `Complex.re ⟪G, X⟫_ℂ`. -/
theorem re_inner_real_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (G X : Matrix m n ℂ) : Complex.re ⟪c • G, X⟫_ℂ = c * Complex.re ⟪G, X⟫_ℂ := by
  rw [frobenius_inner_eq_sum_conj_mul, frobenius_inner_eq_sum_conj_mul,
    Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring

/-- Real scalar multiplication pulls out of the right argument of `⟪G, X⟫_ℝ`. -/
theorem real_inner_matrix_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (G X : Matrix m n ℝ) : ⟪G, c • X⟫_ℝ = c * ⟪G, X⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul]; ring

private theorem trace_inner_C (e : Matrix nOut nIn ℂ) (c : ℂ) (Δ : Matrix nOut r ℂ)
    (x : Matrix r nIn ℂ) : ⟪e, c • Δ * x⟫_ℂ = ⟪star c • (e * xᴴ), Δ⟫_ℂ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_smul, star_star, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul]; congr 1
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

private theorem trace_inner_B (e : Matrix nOut nIn ℂ) (c : ℂ) (Δ : Matrix r nIn ℂ)
    (xd : Matrix r nOut ℂ) : ⟪e, xdᴴ * (c • Δ)⟫_ℂ = ⟪star c • (xd * e), Δ⟫_ℂ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_smul, star_star, Matrix.conjTranspose_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.mul_assoc]

private theorem trace_inner_A (e : Matrix nOut nIn ℂ) (c : ℂ) (Δ : Matrix r r ℂ)
    (xd : Matrix r nOut ℂ) (x : Matrix r nIn ℂ) :
    ⟪e, -(xdᴴ * (c • Δ) * x)⟫_ℂ = ⟪-(star c • (xd * e * xᴴ)), Δ⟫_ℂ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, star_star, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.trace_neg, Matrix.trace_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]; congr 2
  calc (eᴴ * (xdᴴ * Δ * x)).trace = (eᴴ * (xdᴴ * Δ) * x).trace := by simp only [Matrix.mul_assoc]
    _ = (x * (eᴴ * (xdᴴ * Δ))).trace := Matrix.trace_mul_comm _ _
    _ = (x * (eᴴ * xdᴴ) * Δ).trace := by simp only [Matrix.mul_assoc]

/-- The continuous `ℝ`-linear functional `Δ ↦ Complex.re ⟪G, Δ⟫_ℂ` on `Matrix m n ℂ`. -/
def paramSepReInnerCLM {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℂ) :
    Matrix m n ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun Δ ↦ Complex.re ⟪G, Δ⟫_ℂ
    map_add' := fun _ _ ↦ by rw [inner_add_right, Complex.add_re]
    map_smul' := fun c X ↦ re_inner_real_smul_right c G X }

@[simp] theorem paramSepReInnerCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (G Δ : Matrix m n ℂ) : paramSepReInnerCLM G Δ = Complex.re ⟪G, Δ⟫_ℂ := rfl

/-- The continuous `ℝ`-linear functional `Δ ↦ ⟪G, Δ⟫_ℝ` on `Matrix m n ℝ`. -/
def frobeniusRealInnerCLM {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℝ) :
    Matrix m n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun Δ ↦ ⟪G, Δ⟫_ℝ
    map_add' := fun _ _ ↦ inner_add_right _ _ _
    map_smul' := fun c X ↦ real_inner_matrix_smul_right c G X }

@[simp] theorem frobeniusRealInnerCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (G Δ : Matrix m n ℝ) : frobeniusRealInnerCLM G Δ = ⟪G, Δ⟫_ℝ := rfl

private def reInnerLeftCLM {m n : Type*} [Fintype m] [Fintype n] (Y : Matrix m n ℂ) :
    Matrix m n ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun X ↦ Complex.re ⟪X, Y⟫_ℂ
    map_add' := fun _ _ ↦ by rw [inner_add_left, Complex.add_re]
    map_smul' := fun c X ↦ re_inner_real_smul_left c X Y }

private def pairWithCLM {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] [Fintype n] (proj : E →L[ℝ] Matrix m n ℂ) : Matrix m n ℂ →L[ℝ] (E →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun G ↦ (paramSepReInnerCLM G).comp proj
      map_add' := fun G₁ G₂ ↦ ContinuousLinearMap.ext fun Δ ↦ by
        change Complex.re ⟪G₁ + G₂, proj Δ⟫_ℂ =
          Complex.re ⟪G₁, proj Δ⟫_ℂ + Complex.re ⟪G₂, proj Δ⟫_ℂ
        rw [inner_add_left, Complex.add_re]
      map_smul' := fun c G ↦ ContinuousLinearMap.ext fun Δ ↦ re_inner_real_smul_left c G (proj Δ) }

/-- Continuous `ℝ`-linear pairing with a tuple of complex gradients `(G_A, G_B, G_C)`. -/
def paramSepDerivCLM (G_A : ιA → Matrix r r ℂ) (G_B : ιB → Matrix r nIn ℂ)
    (G_C : ιC → Matrix nOut r ℂ) :
    (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Δ ↦ (∑ i, Complex.re ⟪G_A i, Δ.1 i⟫_ℂ) + (∑ j, Complex.re ⟪G_B j, Δ.2.1 j⟫_ℂ) +
        (∑ k, Complex.re ⟪G_C k, Δ.2.2 k⟫_ℂ)
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right, Complex.add_re,
          Finset.sum_add_distrib]; ring
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
          re_inner_real_smul_right, ← Finset.mul_sum]; ring }

@[simp] theorem paramSepDerivCLM_apply (G_A : ιA → Matrix r r ℂ) (G_B : ιB → Matrix r nIn ℂ)
    (G_C : ιC → Matrix nOut r ℂ)
    (Δ : (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ)) :
    paramSepDerivCLM G_A G_B G_C Δ = (∑ i, Complex.re ⟪G_A i, Δ.1 i⟫_ℂ) +
      (∑ j, Complex.re ⟪G_B j, Δ.2.1 j⟫_ℂ) + (∑ k, Complex.re ⟪G_C k, Δ.2.2 k⟫_ℂ) := rfl

/-- Continuous `ℝ`-linear pairing with a tuple of real gradients `(G_A, G_B, G_C)`. -/
def paramSepRealDerivCLM (G_A : ιA → Matrix r r ℝ) (G_B : ιB → Matrix r nIn ℝ)
    (G_C : ιC → Matrix nOut r ℝ) :
    (ιA → Matrix r r ℝ) × (ιB → Matrix r nIn ℝ) × (ιC → Matrix nOut r ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Δ ↦ (∑ i, ⟪G_A i, Δ.1 i⟫_ℝ) + (∑ j, ⟪G_B j, Δ.2.1 j⟫_ℝ) +
        (∑ k, ⟪G_C k, Δ.2.2 k⟫_ℝ)
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_right,
          Finset.sum_add_distrib]; ring
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
          real_inner_matrix_smul_right, ← Finset.mul_sum]; ring }

@[simp] theorem paramSepRealDerivCLM_apply (G_A : ιA → Matrix r r ℝ) (G_B : ιB → Matrix r nIn ℝ)
    (G_C : ιC → Matrix nOut r ℝ)
    (Δ : (ιA → Matrix r r ℝ) × (ιB → Matrix r nIn ℝ) × (ιC → Matrix nOut r ℝ)) :
    paramSepRealDerivCLM G_A G_B G_C Δ = (∑ i, ⟪G_A i, Δ.1 i⟫_ℝ) + (∑ j, ⟪G_B j, Δ.2.1 j⟫_ℝ) +
      (∑ k, ⟪G_C k, Δ.2.2 k⟫_ℝ) := rfl

private theorem matrix_inv_eq_ringInverse [DecidableEq r] (M : Matrix r r ℂ) :
    M⁻¹ = Ring.inverse M := by
  by_cases h : IsUnit M
  · obtain ⟨u, rfl⟩ := h; rw [Ring.inverse_unit]; exact Matrix.inv_eq_right_inv u.mul_inv
  · rw [Ring.inverse_non_unit _ h, Matrix.inv_def]
    have hdet : M.det = 0 := by
      by_contra hne; exact h ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hne))
    rw [hdet, Ring.inverse_zero, zero_smul]

private def matrixMulBilin (l m n : Type*) [Fintype l] [Fintype m] [Fintype n] :
    Matrix l m ℂ →L[ℝ] Matrix m n ℂ →L[ℝ] Matrix l n ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun X ↦
        { toFun := fun Y ↦ X * Y, map_add' := Matrix.mul_add X
          map_smul' := fun c Y ↦ by
            ext a b; simp [Complex.real_smul, Matrix.mul_apply, mul_left_comm, Finset.mul_sum] }
      map_add' := fun X₁ X₂ ↦ by ext Y a b; exact congrFun (congrFun (Matrix.add_mul X₁ X₂ Y) a) b
      map_smul' := fun c X ↦ by
        ext Y a b; simp [Complex.real_smul, Matrix.mul_apply, Finset.mul_sum] }
    1 (fun X Y ↦ by change ‖X * Y‖ ≤ 1 * ‖X‖ * ‖Y‖; rw [one_mul]; exact frobenius_norm_mul X Y)

private def assembleCLM {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    (w : ι → P → ℂ) (p : P) : (ι → Matrix m n ℂ) →L[ℝ] Matrix m n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ paramSepAssemble w M p, map_add' := fun M N ↦ paramSepAssemble_add w M N p
      map_smul' := fun c M ↦ by
        ext a b; simp [paramSepAssemble_apply, Complex.real_smul, Finset.mul_sum, mul_left_comm] }

section Pointwise
variable [DecidableEq r]

private theorem hasFDerivAt_paramSepOutput_pointwise (α : ιA → P → ℂ) (β : ιB → P → ℂ)
    (γ : ιC → P → ℂ) (X : (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ))
    (p : P) (hunit : IsUnit (paramSepAssemble α X.1 p)) :
    HasFDerivAt (fun Z : (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ) ↦
        paramSepOutput α β γ Z.1 Z.2.1 Z.2.2 p)
      ((matrixMulBilin nOut r nIn).flip (paramSepState α β X.1 X.2.1 p)
          ∘L (assembleCLM γ p ∘L ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _)
        + (matrixMulBilin nOut r nIn) (paramSepDualState α γ X.1 X.2.2 p)ᴴ
            ∘L (assembleCLM β p ∘L ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _)
        - (matrixMulBilin nOut r nIn).flip (paramSepState α β X.1 X.2.1 p)
            ∘L (matrixMulBilin nOut r r) (paramSepDualState α γ X.1 X.2.2 p)ᴴ
            ∘L (assembleCLM α p ∘L ContinuousLinearMap.fst ℝ _ _)) X := by
  let L_A := assembleCLM α p ∘L ContinuousLinearMap.fst ℝ (ιA → Matrix r r ℂ)
    ((ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ))
  let L_B := assembleCLM β p ∘L ContinuousLinearMap.fst ℝ (ιB → Matrix r nIn ℂ)
    (ιC → Matrix nOut r ℂ) ∘L ContinuousLinearMap.snd ℝ (ιA → Matrix r r ℂ) _
  let L_C := assembleCLM γ p ∘L ContinuousLinearMap.snd ℝ (ιB → Matrix r nIn ℂ)
    (ιC → Matrix nOut r ℂ) ∘L ContinuousLinearMap.snd ℝ (ιA → Matrix r r ℂ) _
  have hinv0 : HasFDerivAt (fun M : Matrix r r ℂ ↦ M⁻¹) (-ContinuousLinearMap.mulLeftRight ℝ
      (Matrix r r ℂ) (paramSepAssemble α X.1 p)⁻¹ (paramSepAssemble α X.1 p)⁻¹)
      (paramSepAssemble α X.1 p) := by
    rw [show (fun M : Matrix r r ℂ ↦ M⁻¹) = Ring.inverse from funext matrix_inv_eq_ringInverse]
    obtain ⟨u, hu⟩ := hunit
    rw [← (show (↑u⁻¹ : Matrix r r ℂ) = (paramSepAssemble α X.1 p)⁻¹ from by
      rw [← hu]; exact (Matrix.inv_eq_right_inv u.mul_inv).symm), ← hu]
    exact hasFDerivAt_ringInverse (𝕜 := ℝ) u
  refine ((matrixMulBilin nOut r nIn).hasFDerivAt_of_bilinear L_C.hasFDerivAt
    ((matrixMulBilin r r nIn).hasFDerivAt_of_bilinear (hinv0.comp X L_A.hasFDerivAt)
      L_B.hasFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
  change paramSepAssemble γ X.2.2 p * ((paramSepAssemble α X.1 p)⁻¹ * paramSepAssemble β Δ.2.1 p +
      (-((paramSepAssemble α X.1 p)⁻¹ * paramSepAssemble α Δ.1 p *
        (paramSepAssemble α X.1 p)⁻¹)) * paramSepAssemble β X.2.1 p) +
    paramSepAssemble γ Δ.2.2 p * ((paramSepAssemble α X.1 p)⁻¹ * paramSepAssemble β X.2.1 p) = _
  change _ = paramSepAssemble γ Δ.2.2 p * paramSepState α β X.1 X.2.1 p +
    (paramSepDualState α γ X.1 X.2.2 p)ᴴ * paramSepAssemble β Δ.2.1 p -
    (paramSepDualState α γ X.1 X.2.2 p)ᴴ * paramSepAssemble α Δ.1 p *
      paramSepState α β X.1 X.2.1 p
  rw [conjTranspose_paramSepDualState, paramSepState_def]
  simp only [Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, sub_eq_add_neg]; abel

private def pointwiseDerivCLM (α : ιA → P → ℂ) (β : ιB → P → ℂ) (γ : ιC → P → ℂ)
    (y : P → Matrix nOut nIn ℂ)
    (X : (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ)) (p : P) :
    (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ) →L[ℝ] ℝ :=
  paramSepDerivCLM
    (fun i ↦ (-2 : ℂ) • (star (α i p)) • (paramSepDualState α γ X.1 X.2.2 p *
      (paramSepOutput α β γ X.1 X.2.1 X.2.2 p - y p) * (paramSepState α β X.1 X.2.1 p)ᴴ))
    (fun j ↦ (2 : ℂ) • (star (β j p)) •
      (paramSepDualState α γ X.1 X.2.2 p * (paramSepOutput α β γ X.1 X.2.1 X.2.2 p - y p)))
    (fun k ↦ (2 : ℂ) • (star (γ k p)) •
      ((paramSepOutput α β γ X.1 X.2.1 X.2.2 p - y p) * (paramSepState α β X.1 X.2.1 p)ᴴ))

private theorem complex_ofReal_smul_eq {m n : Type*} (c : ℝ) (M : Matrix m n ℂ) :
    ((c : ℂ) • M) = c • M := by ext a b; simp [Complex.real_smul]

private theorem hasFDerivAt_pointwise_sq (α : ιA → P → ℂ) (β : ιB → P → ℂ) (γ : ιC → P → ℂ)
    (y : P → Matrix nOut nIn ℂ)
    (X : (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ))
    (p : P) (hunit : IsUnit (paramSepAssemble α X.1 p)) :
    HasFDerivAt (fun Z : (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ) ↦
        ‖y p - paramSepOutput α β γ Z.1 Z.2.1 Z.2.2 p‖ ^ 2) (pointwiseDerivCLM α β γ y X p) X := by
  rw [show (fun Z : (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ) ↦
      ‖y p - paramSepOutput α β γ Z.1 Z.2.1 Z.2.2 p‖ ^ 2) = fun Z ↦ Complex.re
      ⟪paramSepOutput α β γ Z.1 Z.2.1 Z.2.2 p - y p, paramSepOutput α β γ Z.1 Z.2.1 Z.2.2 p - y p⟫_ℂ
      from funext fun Z ↦ by rw [norm_sub_rev, inner_self_eq_norm_sq_to_K]; norm_cast]
  have hsub := (hasFDerivAt_paramSepOutput_pointwise α β γ X p hunit).sub_const (y p)
  refine (Complex.reCLM.hasFDerivAt.comp X (hsub.inner ℂ hsub)).congr_fderiv
    (ContinuousLinearMap.ext fun Δ ↦ ?_)
  set e := paramSepOutput α β γ X.1 X.2.1 X.2.2 p - y p
  set x := paramSepState α β X.1 X.2.1 p; set xd := paramSepDualState α γ X.1 X.2.2 p
  have hsymm : ∀ w : Matrix nOut nIn ℂ,
      Complex.re (⟪e, w⟫_ℂ + ⟪w, e⟫_ℂ) = 2 * Complex.re ⟪e, w⟫_ℂ :=
    fun w ↦ by rw [Complex.add_re, ← inner_conj_symm w e, Complex.conj_re]; ring
  change Complex.re (⟪e, paramSepAssemble γ Δ.2.2 p * x + xdᴴ * paramSepAssemble β Δ.2.1 p -
      xdᴴ * paramSepAssemble α Δ.1 p * x⟫_ℂ + ⟪paramSepAssemble γ Δ.2.2 p * x +
      xdᴴ * paramSepAssemble β Δ.2.1 p - xdᴴ * paramSepAssemble α Δ.1 p * x, e⟫_ℂ) = _
  rw [hsymm, inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re]
  have hC : 2 * Complex.re ⟪e, paramSepAssemble γ Δ.2.2 p * x⟫_ℂ =
      ∑ k, Complex.re ⟪(2 : ℂ) • (star (γ k p)) • (e * xᴴ), Δ.2.2 k⟫_ℂ := by
    rw [paramSepAssemble_def, Matrix.sum_mul, inner_sum, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [trace_inner_C, show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num,
        complex_ofReal_smul_eq, re_inner_real_smul_left]
  have hB : 2 * Complex.re ⟪e, xdᴴ * paramSepAssemble β Δ.2.1 p⟫_ℂ =
      ∑ j, Complex.re ⟪(2 : ℂ) • (star (β j p)) • (xd * e), Δ.2.1 j⟫_ℂ := by
    rw [paramSepAssemble_def, Matrix.mul_sum, inner_sum, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [trace_inner_B, show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num,
        complex_ofReal_smul_eq, re_inner_real_smul_left]
  have hA : -(2 * Complex.re ⟪e, xdᴴ * paramSepAssemble α Δ.1 p * x⟫_ℂ) =
      ∑ i, Complex.re ⟪(-2 : ℂ) • (star (α i p)) • (xd * e * xᴴ), Δ.1 i⟫_ℂ := by
    rw [paramSepAssemble_def, Matrix.mul_sum, Matrix.sum_mul, inner_sum, Complex.re_sum,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have h1 := trace_inner_A e (α i p) (Δ.1 i) xd x; rw [inner_neg_right, inner_neg_left] at h1
      rw [neg_inj.mp h1, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) from by norm_num,
        complex_ofReal_smul_eq, re_inner_real_smul_left]; ring
  simp only [pointwiseDerivCLM, paramSepDerivCLM_apply]; linarith

private theorem norm_re_inner_le {m n : Type*} [Fintype m] [Fintype n]
    (G Y : Matrix m n ℂ) {c d : ℝ} (hG : ‖G‖ ≤ c) (hY : ‖Y‖ ≤ d) :
    ‖Complex.re ⟪G, Y⟫_ℂ‖ ≤ c * d :=
  (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm G Y).trans
    (mul_le_mul hG hY (norm_nonneg _) ((norm_nonneg G).trans hG)))

private theorem norm_pointwiseDerivCLM_le (α : ιA → P → ℂ) (β : ιB → P → ℂ) (γ : ιC → P → ℂ)
    (y : P → Matrix nOut nIn ℂ)
    (X : (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ)) (p : P) :
    ‖pointwiseDerivCLM α β γ y X p‖ ≤
      (∑ i, 2 * ‖α i p‖ * ‖paramSepDualState α γ X.1 X.2.2 p‖ *
          ‖paramSepOutput α β γ X.1 X.2.1 X.2.2 p - y p‖ * ‖paramSepState α β X.1 X.2.1 p‖) +
      (∑ j, 2 * ‖β j p‖ * ‖paramSepDualState α γ X.1 X.2.2 p‖ *
          ‖paramSepOutput α β γ X.1 X.2.1 X.2.2 p - y p‖) +
      (∑ k, 2 * ‖γ k p‖ * ‖paramSepOutput α β γ X.1 X.2.1 X.2.2 p - y p‖ *
          ‖paramSepState α β X.1 X.2.1 p‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Δ ↦ ?_
  set e := paramSepOutput α β γ X.1 X.2.1 X.2.2 p - y p
  set x := paramSepState α β X.1 X.2.1 p; set xd := paramSepDualState α γ X.1 X.2.2 p
  have h1 : ∀ i, ‖Complex.re ⟪(-2 : ℂ) • (star (α i p)) • (xd * e * xᴴ), Δ.1 i⟫_ℂ‖ ≤
      2 * ‖α i p‖ * ‖xd‖ * ‖e‖ * ‖x‖ * ‖Δ‖ := fun i ↦
    norm_re_inner_le _ _ (by
      rw [norm_smul, norm_smul, norm_neg, Complex.norm_ofNat, norm_star]
      have hm : ‖xd * e * xᴴ‖ ≤ ‖xd‖ * ‖e‖ * ‖x‖ :=
        (frobenius_norm_mul (xd * e) xᴴ).trans <| by
          rw [frobenius_norm_conjTranspose]
          exact mul_le_mul_of_nonneg_right (frobenius_norm_mul xd e) (norm_nonneg _)
      nlinarith [norm_nonneg (α i p)]) ((norm_le_pi_norm Δ.1 i).trans (norm_fst_le Δ))
  have h2 : ∀ j, ‖Complex.re ⟪(2 : ℂ) • (star (β j p)) • (xd * e), Δ.2.1 j⟫_ℂ‖ ≤
      2 * ‖β j p‖ * ‖xd‖ * ‖e‖ * ‖Δ‖ := fun j ↦
    norm_re_inner_le _ _ (by
      rw [norm_smul, norm_smul, Complex.norm_ofNat, norm_star]
      nlinarith [norm_nonneg (β j p), frobenius_norm_mul xd e])
      ((norm_le_pi_norm Δ.2.1 j).trans ((norm_fst_le Δ.2).trans (norm_snd_le Δ)))
  have h3 : ∀ k, ‖Complex.re ⟪(2 : ℂ) • (star (γ k p)) • (e * xᴴ), Δ.2.2 k⟫_ℂ‖ ≤
      2 * ‖γ k p‖ * ‖e‖ * ‖x‖ * ‖Δ‖ := fun k ↦
    norm_re_inner_le _ _ (by
      rw [norm_smul, norm_smul, Complex.norm_ofNat, norm_star]
      have hm : ‖e * xᴴ‖ ≤ ‖e‖ * ‖x‖ := by
        rw [← frobenius_norm_conjTranspose x]; exact frobenius_norm_mul e xᴴ
      nlinarith [norm_nonneg (γ k p)])
      ((norm_le_pi_norm Δ.2.2 k).trans ((norm_snd_le Δ.2).trans (norm_snd_le Δ)))
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ h1 i))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ h2 j))))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ h3 k)))).trans_eq ?_
  simp_rw [← Finset.sum_mul]; ring
end Pointwise

section IntegralFDeriv
variable [DecidableEq r] [MeasurableSpace P] {α : ιA → P → ℂ} {β : ιB → P → ℂ} {γ : ιC → P → ℂ}
  {y : P → Matrix nOut nIn ℂ} {μ : Measure P}

private theorem integral_pointwiseDerivCLM (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ)
    (C : ιC → Matrix nOut r ℂ) (hAdm : IsParamSepAdmissible α β γ y μ A)
    (hφ_int : Integrable (pointwiseDerivCLM α β γ y (A, B, C)) μ) :
    ∫ p, pointwiseDerivCLM α β γ y (A, B, C) p ∂μ = paramSepDerivCLM (paramSepGradA α β γ y μ A B C)
      (paramSepGradB α β γ y μ A B C) (paramSepGradC α β γ y μ A B C) := by
  refine ContinuousLinearMap.ext fun Δ ↦ ?_
  rw [ContinuousLinearMap.integral_apply hφ_int Δ]
  have hA_i : ∀ i, Integrable (fun p ↦ (-2 : ℂ) • (star (α i p)) •
      (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p) *
        (paramSepState α β A B p)ᴴ)) μ :=
    fun i ↦ (integrable_paramSepGradA B C i hAdm).smul (-2 : ℂ)
  have hB_i : ∀ j, Integrable (fun p ↦ (2 : ℂ) • (star (β j p)) •
      (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p))) μ :=
    fun j ↦ (integrable_paramSepGradB B C j hAdm).smul (2 : ℂ)
  have hC_i : ∀ k, Integrable (fun p ↦ (2 : ℂ) • (star (γ k p)) •
      ((paramSepOutput α β γ A B C p - y p) * (paramSepState α β A B p)ᴴ)) μ :=
    fun k ↦ (integrable_paramSepGradC B C k hAdm).smul (2 : ℂ)
  have hiA : ∀ i, Integrable (fun p ↦ Complex.re ⟪(-2 : ℂ) • (star (α i p)) •
      (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p) *
        (paramSepState α β A B p)ᴴ), Δ.1 i⟫_ℂ) μ :=
    fun i ↦ (reInnerLeftCLM (Δ.1 i)).integrable_comp (hA_i i)
  have hiB : ∀ j, Integrable (fun p ↦ Complex.re ⟪(2 : ℂ) • (star (β j p)) •
      (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p)), Δ.2.1 j⟫_ℂ) μ :=
    fun j ↦ (reInnerLeftCLM (Δ.2.1 j)).integrable_comp (hB_i j)
  have hiC : ∀ k, Integrable (fun p ↦ Complex.re ⟪(2 : ℂ) • (star (γ k p)) •
      ((paramSepOutput α β γ A B C p - y p) * (paramSepState α β A B p)ᴴ), Δ.2.2 k⟫_ℂ) μ :=
    fun k ↦ (reInnerLeftCLM (Δ.2.2 k)).integrable_comp (hC_i k)
  let sA : P → ℝ := fun p ↦ ∑ i, Complex.re ⟪(-2 : ℂ) • (star (α i p)) •
    (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p) *
      (paramSepState α β A B p)ᴴ), Δ.1 i⟫_ℂ
  let sB : P → ℝ := fun p ↦ ∑ j, Complex.re ⟪(2 : ℂ) • (star (β j p)) •
    (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p)), Δ.2.1 j⟫_ℂ
  let sC : P → ℝ := fun p ↦ ∑ k, Complex.re ⟪(2 : ℂ) • (star (γ k p)) •
    ((paramSepOutput α β γ A B C p - y p) * (paramSepState α β A B p)ᴴ), Δ.2.2 k⟫_ℂ
  have hsA : Integrable sA μ := integrable_finsetSum _ fun i _ ↦ hiA i
  have hsB : Integrable sB μ := integrable_finsetSum _ fun j _ ↦ hiB j
  have hsC : Integrable sC μ := integrable_finsetSum _ fun k _ ↦ hiC k
  have hsAB : Integrable (fun p ↦ sA p + sB p) μ := hsA.add hsB
  change ∫ p, (sA p + sB p) + sC p ∂μ = _
  rw [integral_add hsAB hsC, integral_add hsA hsB]
  simp only [sA, sB, sC, paramSepDerivCLM_apply]
  rw [integral_finsetSum _ fun i _ ↦ hiA i, integral_finsetSum _ fun j _ ↦ hiB j,
    integral_finsetSum _ fun k _ ↦ hiC k]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ by
      change ∫ p, reInnerLeftCLM (Δ.1 i) _ ∂μ = reInnerLeftCLM (Δ.1 i) _
      rw [(reInnerLeftCLM (Δ.1 i)).integral_comp_comm (hA_i i), paramSepGradA_def, integral_smul])
    (Finset.sum_congr rfl fun j _ ↦ by
      change ∫ p, reInnerLeftCLM (Δ.2.1 j) _ ∂μ = reInnerLeftCLM (Δ.2.1 j) _
      rw [(reInnerLeftCLM (Δ.2.1 j)).integral_comp_comm (hB_i j),
        paramSepGradB_def, integral_smul]))
    (Finset.sum_congr rfl fun k _ ↦ by
      change ∫ p, reInnerLeftCLM (Δ.2.2 k) _ ∂μ = reInnerLeftCLM (Δ.2.2 k) _
      rw [(reInnerLeftCLM (Δ.2.2 k)).integral_comp_comm (hC_i k), paramSepGradC_def, integral_smul])

/-- Joint Fréchet derivative over `ℝ` of `paramSepSqError` at an admissible `(A, B, C)`. -/
theorem hasFDerivAt_paramSepSqError (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ)
    (C : ιC → Matrix nOut r ℂ) (hAdm : IsParamSepAdmissible α β γ y μ A) :
    HasFDerivAt
      (fun X : (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ) ↦
        paramSepSqError α β γ y μ X.1 X.2.1 X.2.2)
      (paramSepDerivCLM (paramSepGradA α β γ y μ A B C)
        (paramSepGradB α β γ y μ A B C) (paramSepGradC α β γ y μ A B C)) (A, B, C) := by
  choose M0 hM0 using hAdm.essBound_alpha_inv
  let M : ιA → ℝ := fun i ↦ max (M0 i) 0
  have hM_nn : ∀ i, 0 ≤ M i := fun _ ↦ le_max_right _ _
  have hS_nn : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ ↦ hM_nn i
  let ε : ℝ := min (2 * (∑ i, M i + 1))⁻¹ 1
  have hε : 0 < ε := lt_min (inv_pos.mpr (by linarith)) one_pos
  let R_B : ℝ := ∑ j, (‖B j‖ + 1) ^ 2; let R_C : ℝ := ∑ k, (‖C k‖ + 1) ^ 2
  let R_BC : ℝ := ∑ j, ∑ k, ((‖C k‖ + 1) * (‖B j‖ + 1)) ^ 2
  let N : ℝ := (Fintype.card ιA + Fintype.card ιB + Fintype.card ιC : ℝ)
  let K_w : ℝ := 4 * (∑ i, (2 * M i) ^ 2 * R_BC + Fintype.card ιB * R_C + Fintype.card ιC * R_B)
  let bound : P → ℝ := fun p ↦
    2 * N * (‖y p‖ ^ 2 + 4 * R_BC * paramSepWeightedSqSum α β γ A p) +
      K_w * paramSepWeightedSqSum α β γ A p
  have hbound_int : Integrable bound μ :=
    ((hAdm.5.add ((integrable_paramSepWeightedSqSum hAdm).const_mul
      (4 * R_BC))).const_mul (2 * N)).add
      ((integrable_paramSepWeightedSqSum hAdm).const_mul K_w)
  have hF_meas : ∀ᶠ X : (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ)
      in 𝓝 (A, B, C),
      AEStronglyMeasurable (fun p ↦ ‖y p - paramSepOutput α β γ X.1 X.2.1 X.2.2 p‖ ^ 2) μ :=
    Eventually.of_forall fun X ↦ (hAdm.1.sub
      (aestronglyMeasurable_paramSepOutput hAdm.2 hAdm.3 hAdm.4 X.1 X.2.1 X.2.2)).norm.pow 2
  have hF'_meas : AEStronglyMeasurable (pointwiseDerivCLM α β γ y (A, B, C)) μ := by
    let pA : ιA → _ →L[ℝ] Matrix r r ℂ := fun i ↦ ContinuousLinearMap.proj (R := ℝ) i ∘L
      ContinuousLinearMap.fst ℝ (ιA → Matrix r r ℂ)
        ((ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ))
    let pB : ιB → _ →L[ℝ] Matrix r nIn ℂ := fun j ↦ ContinuousLinearMap.proj (R := ℝ) j ∘L
      ContinuousLinearMap.fst ℝ (ιB → Matrix r nIn ℂ) (ιC → Matrix nOut r ℂ) ∘L
      ContinuousLinearMap.snd ℝ (ιA → Matrix r r ℂ) _
    let pC : ιC → _ →L[ℝ] Matrix nOut r ℂ := fun k ↦ ContinuousLinearMap.proj (R := ℝ) k ∘L
      ContinuousLinearMap.snd ℝ (ιB → Matrix r nIn ℂ) (ιC → Matrix nOut r ℂ) ∘L
      ContinuousLinearMap.snd ℝ (ιA → Matrix r r ℂ) _
    rw [show pointwiseDerivCLM α β γ y (A, B, C) = fun p ↦
        (∑ i, pairWithCLM (pA i) ((-2 : ℂ) • (star (α i p)) • (paramSepDualState α γ A C p *
          (paramSepOutput α β γ A B C p - y p) * (paramSepState α β A B p)ᴴ))) +
        (∑ j, pairWithCLM (pB j) ((2 : ℂ) • (star (β j p)) •
          (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p)))) +
        (∑ k, pairWithCLM (pC k) ((2 : ℂ) • (star (γ k p)) •
          ((paramSepOutput α β γ A B C p - y p) * (paramSepState α β A B p)ᴴ))) from
      funext fun p ↦ ContinuousLinearMap.ext fun Δ ↦ by
        simp only [pointwiseDerivCLM, paramSepDerivCLM_apply, add_apply, FunLike.coe_sum,
          Finset.sum_apply, pairWithCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, ContinuousLinearMap.comp_apply, paramSepReInnerCLM_apply, pA, pB, pC,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd']]
    exact ((Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (pairWithCLM (pA i)).continuous
        |>.comp_aestronglyMeasurable
          ((integrable_paramSepGradA B C i hAdm).smul (-2 : ℂ)).aestronglyMeasurable).add
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ (pairWithCLM (pB j)).continuous
        |>.comp_aestronglyMeasurable
          ((integrable_paramSepGradB B C j hAdm).smul (2 : ℂ)).aestronglyMeasurable)).add
      (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (pairWithCLM (pC k)).continuous
        |>.comp_aestronglyMeasurable
          ((integrable_paramSepGradC B C k hAdm).smul (2 : ℂ)).aestronglyMeasurable)
  have hallM : ∀ᵐ p ∂μ, ∀ i, ‖α i p • (paramSepAssemble α A p)⁻¹‖ ≤ M i :=
    ae_all_iff.mpr fun i ↦ (hM0 i).mono fun _ hp ↦ hp.trans (le_max_left _ _)
  have h_ae : ∀ᵐ p ∂μ, ∀ X ∈ Metric.ball (A, B, C) ε, ‖pointwiseDerivCLM α β γ y X p‖ ≤ bound p ∧
      HasFDerivAt (fun Z : (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ) ↦
          ‖y p - paramSepOutput α β γ Z.1 Z.2.1 Z.2.2 p‖ ^ 2)
        (pointwiseDerivCLM α β γ y X p) X := by
    filter_upwards [hAdm.ae_isUnit, hallM] with p hunit hp X hX
    rw [Metric.mem_ball, dist_eq_norm] at hX
    have ⟨huX, hinvX⟩ := paramSepAssemble_perturbation_bound hM_nn hunit hp
      ((norm_fst_le (X - (A, B, C))).trans_lt (hX.trans_le (min_le_left _ _)))
    refine ⟨?_, hasFDerivAt_pointwise_sq α β γ y X p huX⟩
    have hBj : ∀ j, ‖X.2.1 j‖ ≤ ‖B j‖ + 1 := fun j ↦ by
      have h1 : ‖X.2.1 j - B j‖ ≤ 1 := ((norm_le_pi_norm (X.2.1 - B) j).trans ((norm_fst_le
        (X.2 - (B, C))).trans (norm_snd_le (X - (A, B, C))))).trans (hX.le.trans (min_le_right _ _))
      have := norm_add_le (X.2.1 j - B j) (B j); simp only [sub_add_cancel] at this; linarith
    have hCk : ∀ k, ‖X.2.2 k‖ ≤ ‖C k‖ + 1 := fun k ↦ by
      have h1 : ‖X.2.2 k - C k‖ ≤ 1 := ((norm_le_pi_norm (X.2.2 - C) k).trans ((norm_snd_le
        (X.2 - (B, C))).trans (norm_snd_le (X - (A, B, C))))).trans (hX.le.trans (min_le_right _ _))
      have := norm_add_le (X.2.2 k - C k) (C k); simp only [sub_add_cancel] at this; linarith
    have hwX : paramSepWeightedSqSum α β γ X.1 p ≤ 4 * paramSepWeightedSqSum α β γ A p := by
      simp only [paramSepWeightedSqSum_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      have h1 : ‖β j p‖ * ‖γ k p‖ * ‖(paramSepAssemble α X.1 p)⁻¹‖ ≤
          2 * (‖β j p‖ * ‖γ k p‖ * ‖(paramSepAssemble α A p)⁻¹‖) :=
        (mul_le_mul_of_nonneg_left hinvX (by positivity)).trans_eq (by ring)
      nlinarith [pow_le_pow_left₀ (by positivity) h1 2]
    have hRB_le : ∑ j, ‖X.2.1 j‖ ^ 2 ≤ R_B :=
      Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hBj j) 2
    have hRC_le : ∑ k, ‖X.2.2 k‖ ^ 2 ≤ R_C :=
      Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hCk k) 2
    have hRBC_le : ∑ j, ∑ k, (‖X.2.2 k‖ * ‖X.2.1 j‖) ^ 2 ≤ R_BC :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (by positivity)
        (mul_le_mul (hCk k) (hBj j) (norm_nonneg _) (by positivity)) 2
    set e := paramSepOutput α β γ X.1 X.2.1 X.2.2 p - y p
    have hRBC_nn : 0 ≤ R_BC := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have he_sq : ‖e‖ ^ 2 ≤ 2 * (‖y p‖ ^ 2 + 4 * R_BC * paramSepWeightedSqSum α β γ A p) := by
      have hout : ‖paramSepOutput α β γ X.1 X.2.1 X.2.2 p‖ ^ 2 ≤
          4 * R_BC * paramSepWeightedSqSum α β γ A p :=
        (norm_paramSepOutput_sq_le α β γ X.1 X.2.1 X.2.2 p).trans (by
          have := mul_le_mul hRBC_le hwX (paramSepWeightedSqSum_nonneg α β γ X.1 p) hRBC_nn
          linarith)
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le (paramSepOutput α β γ X.1 X.2.1 X.2.2 p) (y p)) 2
      nlinarith [sq_nonneg (‖paramSepOutput α β γ X.1 X.2.1 X.2.2 p‖ - ‖y p‖)]
    have hsumA : ∑ i, 2 * ‖α i p‖ * ‖paramSepDualState α γ X.1 X.2.2 p‖ * ‖e‖ *
        ‖paramSepState α β X.1 X.2.1 p‖ ≤
        Fintype.card ιA * ‖e‖ ^ 2 +
          4 * (∑ i, (2 * M i) ^ 2 * R_BC) * paramSepWeightedSqSum α β γ A p := by
      calc ∑ i, 2 * ‖α i p‖ * ‖paramSepDualState α γ X.1 X.2.2 p‖ * ‖e‖ *
            ‖paramSepState α β X.1 X.2.1 p‖
          ≤ ∑ i, (‖e‖ ^ 2 + 4 * ((2 * M i) ^ 2 * R_BC) * paramSepWeightedSqSum α β γ A p) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            set v := ‖α i p‖ * ‖paramSepDualState α γ X.1 X.2.2 p‖ *
              ‖paramSepState α β X.1 X.2.1 p‖
            have hM_i : ‖α i p • (paramSepAssemble α X.1 p)⁻¹‖ ≤ 2 * M i := by
              rw [norm_smul]; have hpi := hp i; rw [norm_smul] at hpi
              nlinarith [norm_nonneg (α i p)]
            have hm1 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hM_i 2) hRBC_le
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
            have hm2 := mul_le_mul hm1 hwX (paramSepWeightedSqSum_nonneg α β γ X.1 p)
              (mul_nonneg (sq_nonneg _) hRBC_nn)
            have hv := (norm_alpha_dualState_state_sq_le α β γ X.1 X.2.1 X.2.2 i p).trans
              (by linarith : _ ≤ 4 * ((2 * M i) ^ 2 * R_BC) * paramSepWeightedSqSum α β γ A p)
            nlinarith [sq_nonneg (‖e‖ - v)]
        _ = Fintype.card ιA * ‖e‖ ^ 2 +
            4 * (∑ i, (2 * M i) ^ 2 * R_BC) * paramSepWeightedSqSum α β γ A p := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
              ← Finset.sum_mul, ← Finset.mul_sum]
    have hsumB : ∑ j, 2 * ‖β j p‖ * ‖paramSepDualState α γ X.1 X.2.2 p‖ * ‖e‖ ≤
        Fintype.card ιB * ‖e‖ ^ 2 +
          4 * (Fintype.card ιB * R_C) * paramSepWeightedSqSum α β γ A p := by
      calc ∑ j, 2 * ‖β j p‖ * ‖paramSepDualState α γ X.1 X.2.2 p‖ * ‖e‖
          ≤ ∑ _ : ιB, (‖e‖ ^ 2 + 4 * R_C * paramSepWeightedSqSum α β γ A p) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            set v := ‖β j p‖ * ‖paramSepDualState α γ X.1 X.2.2 p‖
            have hv : v ^ 2 ≤ 4 * R_C * paramSepWeightedSqSum α β γ A p :=
              (norm_beta_mul_paramSepDualState_sq_le α β γ X.1 X.2.2 j p).trans (by
                have := mul_le_mul hRC_le hwX (paramSepWeightedSqSum_nonneg α β γ X.1 p)
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _); linarith)
            nlinarith [sq_nonneg (‖e‖ - v)]
        _ = Fintype.card ιB * ‖e‖ ^ 2 +
            4 * (Fintype.card ιB * R_C) * paramSepWeightedSqSum α β γ A p := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring
    have hsumC : ∑ k, 2 * ‖γ k p‖ * ‖e‖ * ‖paramSepState α β X.1 X.2.1 p‖ ≤
        Fintype.card ιC * ‖e‖ ^ 2 +
          4 * (Fintype.card ιC * R_B) * paramSepWeightedSqSum α β γ A p := by
      calc ∑ k, 2 * ‖γ k p‖ * ‖e‖ * ‖paramSepState α β X.1 X.2.1 p‖
          ≤ ∑ _ : ιC, (‖e‖ ^ 2 + 4 * R_B * paramSepWeightedSqSum α β γ A p) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            set v := ‖γ k p‖ * ‖paramSepState α β X.1 X.2.1 p‖
            have hv : v ^ 2 ≤ 4 * R_B * paramSepWeightedSqSum α β γ A p :=
              (norm_gamma_mul_paramSepState_sq_le α β γ X.1 X.2.1 k p).trans (by
                have := mul_le_mul hRB_le hwX (paramSepWeightedSqSum_nonneg α β γ X.1 p)
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _); linarith)
            nlinarith [sq_nonneg (‖e‖ - v)]
        _ = Fintype.card ιC * ‖e‖ ^ 2 +
            4 * (Fintype.card ιC * R_B) * paramSepWeightedSqSum α β γ A p := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring
    have htot := (norm_pointwiseDerivCLM_le α β γ y X p).trans
      (add_le_add (add_le_add hsumA hsumB) hsumC)
    have hN := mul_le_mul_of_nonneg_left he_sq (show 0 ≤ N by positivity)
    simp only [bound, N, K_w] at hN ⊢; linarith
  have hφ_int := hbound_int.mono' hF'_meas
    (h_ae.mono fun _ hp ↦ (hp (A, B, C) (Metric.mem_ball_self hε)).1)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds (A, B, C) hε)
    hF_meas (integrable_paramSepSqError_integrand B C hAdm) hF'_meas
    (h_ae.mono fun _ hp X hX ↦ (hp X hX).1) hbound_int (h_ae.mono fun _ hp X hX ↦ (hp X hX).2)
  rwa [integral_pointwiseDerivCLM A B C hAdm hφ_int] at hmain

private def ofRealTripleCLM :
    ((ιA → Matrix r r ℝ) × (ιB → Matrix r nIn ℝ) × (ιC → Matrix nOut r ℝ)) →L[ℝ]
      ((ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (ofRealMatrixTuple X.1, ofRealMatrixTuple X.2.1, ofRealMatrixTuple X.2.2)
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }

/-- Joint Fréchet derivative of `paramSepRealSqError` at an admissible real triple `(A, B, C)`. -/
theorem hasFDerivAt_paramSepRealSqError (A : ιA → Matrix r r ℝ) (B : ιB → Matrix r nIn ℝ)
    (C : ιC → Matrix nOut r ℝ) (hAdm : IsParamSepAdmissible α β γ y μ (ofRealMatrixTuple A)) :
    HasFDerivAt
      (fun X : (ιA → Matrix r r ℝ) × (ιB → Matrix r nIn ℝ) × (ιC → Matrix nOut r ℝ) ↦
        paramSepRealSqError α β γ y μ X.1 X.2.1 X.2.2)
      (paramSepRealDerivCLM
        (fun i ↦ (paramSepGradA α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
          (ofRealMatrixTuple C) i).map Complex.re)
        (fun j ↦ (paramSepGradB α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
          (ofRealMatrixTuple C) j).map Complex.re)
        (fun k ↦ (paramSepGradC α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
          (ofRealMatrixTuple C) k).map Complex.re)) (A, B, C) := by
  have h := (hasFDerivAt_paramSepSqError (ofRealMatrixTuple A) (ofRealMatrixTuple B)
    (ofRealMatrixTuple C) hAdm).comp (A, B, C)
    (ofRealTripleCLM (ιA := ιA) (ιB := ιB) (ιC := ιC) (r := r) (nIn := nIn)
      (nOut := nOut)).hasFDerivAt
  refine h.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
  simp [ofRealTripleCLM, ofRealMatrixTuple_def]

private def singlePiCLM {ι m n 𝕜 : Type*} [DecidableEq ι] [Fintype m] [Fintype n]
    [RCLike 𝕜] (i : ι) : Matrix m n 𝕜 →L[ℝ] (ι → Matrix m n 𝕜) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Pi.single (M := fun _ : ι ↦ Matrix m n 𝕜) i M
      map_add' := fun M N ↦ by ext i' a b; by_cases h : i' = i <;> simp [h]
      map_smul' := fun c M ↦ by ext i' a b; by_cases h : i' = i <;> simp [h] }

private theorem hasFDerivAt_update {ι m n 𝕜 : Type*} [DecidableEq ι] [Fintype m]
    [Fintype n] [RCLike 𝕜] (M : ι → Matrix m n 𝕜) (i : ι) :
    HasFDerivAt (Function.update M i) (singlePiCLM i) (M i) := by
  refine hasFDerivAt_pi'' fun j ↦ ?_
  rcases eq_or_ne j i with rfl | hij
  · exact (hasFDerivAt_id (M j)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp) |>.congr_fderiv
      (ContinuousLinearMap.ext fun Δ ↦ by ext a b; simp [singlePiCLM])
  · exact (hasFDerivAt_const (M j) (M i)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [hij]) |>.congr_fderiv
      (ContinuousLinearMap.ext fun Δ ↦ by ext a b; simp [singlePiCLM, hij])

section Partials
variable (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ) (C : ιC → Matrix nOut r ℂ)
/-- Partial `ℝ`-Fréchet derivative of `paramSepSqError` with respect to `A i`. -/
theorem hasFDerivAt_paramSepSqError_A [DecidableEq ιA] (i : ιA)
    (hAdm : IsParamSepAdmissible α β γ y μ A) :
    HasFDerivAt (fun M ↦ paramSepSqError α β γ y μ (Function.update A i M) B C)
      (paramSepReInnerCLM (paramSepGradA α β γ y μ A B C i)) (A i) := by
  have hbase := hasFDerivAt_paramSepSqError A B C hAdm; rw [← Function.update_eq_self i A] at hbase
  refine (hbase.comp (A i) ((hasFDerivAt_update A i).prodMk ((hasFDerivAt_const B (A i)).prodMk
    (hasFDerivAt_const C (A i))))).congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    Pi.zero_apply, paramSepDerivCLM_apply, paramSepReInnerCLM_apply, singlePiCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, inner_zero_right,
    Complex.zero_re, Finset.sum_const_zero, add_zero, Function.update_eq_self]
  exact sum_re_inner_single _ i Δ

/-- Partial `ℝ`-Fréchet derivative of `paramSepSqError` with respect to `B j`. -/
theorem hasFDerivAt_paramSepSqError_B [DecidableEq ιB] (j : ιB)
    (hAdm : IsParamSepAdmissible α β γ y μ A) :
    HasFDerivAt (fun M ↦ paramSepSqError α β γ y μ A (Function.update B j M) C)
      (paramSepReInnerCLM (paramSepGradB α β γ y μ A B C j)) (B j) := by
  have hbase := hasFDerivAt_paramSepSqError A B C hAdm; rw [← Function.update_eq_self j B] at hbase
  refine (hbase.comp (B j) ((hasFDerivAt_const A (B j)).prodMk ((hasFDerivAt_update B j).prodMk
    (hasFDerivAt_const C (B j))))).congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    Pi.zero_apply, paramSepDerivCLM_apply, paramSepReInnerCLM_apply, singlePiCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, inner_zero_right,
    Complex.zero_re, Finset.sum_const_zero, add_zero, zero_add, Function.update_eq_self]
  exact sum_re_inner_single _ j Δ

/-- Partial `ℝ`-Fréchet derivative of `paramSepSqError` with respect to `C k`. -/
theorem hasFDerivAt_paramSepSqError_C [DecidableEq ιC] (k : ιC)
    (hAdm : IsParamSepAdmissible α β γ y μ A) :
    HasFDerivAt (fun M ↦ paramSepSqError α β γ y μ A B (Function.update C k M))
      (paramSepReInnerCLM (paramSepGradC α β γ y μ A B C k)) (C k) := by
  have hbase := hasFDerivAt_paramSepSqError A B C hAdm; rw [← Function.update_eq_self k C] at hbase
  refine (hbase.comp (C k) ((hasFDerivAt_const A (C k)).prodMk ((hasFDerivAt_const B (C k)).prodMk
    (hasFDerivAt_update C k)))).congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    Pi.zero_apply, paramSepDerivCLM_apply, paramSepReInnerCLM_apply, singlePiCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, inner_zero_right,
    Complex.zero_re, Finset.sum_const_zero, zero_add, Function.update_eq_self]
  exact sum_re_inner_single _ k Δ
end Partials

section RealPartials
variable (A : ιA → Matrix r r ℝ) (B : ιB → Matrix r nIn ℝ) (C : ιC → Matrix nOut r ℝ)
/-- Partial Fréchet derivative of `paramSepRealSqError` with respect to `A i`. -/
theorem hasFDerivAt_paramSepRealSqError_A [DecidableEq ιA] (i : ιA)
    (hAdm : IsParamSepAdmissible α β γ y μ (ofRealMatrixTuple A)) :
    HasFDerivAt (fun M ↦ paramSepRealSqError α β γ y μ (Function.update A i M) B C)
      (frobeniusRealInnerCLM ((paramSepGradA α β γ y μ (ofRealMatrixTuple A)
        (ofRealMatrixTuple B) (ofRealMatrixTuple C) i).map Complex.re)) (A i) := by
  have hbase := hasFDerivAt_paramSepRealSqError A B C hAdm
  rw [← Function.update_eq_self i A] at hbase
  refine (hbase.comp (A i) ((hasFDerivAt_update A i).prodMk ((hasFDerivAt_const B (A i)).prodMk
    (hasFDerivAt_const C (A i))))).congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    Pi.zero_apply, paramSepRealDerivCLM_apply, frobeniusRealInnerCLM_apply, singlePiCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, inner_zero_right,
    Finset.sum_const_zero, add_zero, Function.update_eq_self]
  exact sum_real_inner_single _ i Δ

/-- Partial Fréchet derivative of `paramSepRealSqError` with respect to `B j`. -/
theorem hasFDerivAt_paramSepRealSqError_B [DecidableEq ιB] (j : ιB)
    (hAdm : IsParamSepAdmissible α β γ y μ (ofRealMatrixTuple A)) :
    HasFDerivAt (fun M ↦ paramSepRealSqError α β γ y μ A (Function.update B j M) C)
      (frobeniusRealInnerCLM ((paramSepGradB α β γ y μ (ofRealMatrixTuple A)
        (ofRealMatrixTuple B) (ofRealMatrixTuple C) j).map Complex.re)) (B j) := by
  have hbase := hasFDerivAt_paramSepRealSqError A B C hAdm
  rw [← Function.update_eq_self j B] at hbase
  refine (hbase.comp (B j) ((hasFDerivAt_const A (B j)).prodMk ((hasFDerivAt_update B j).prodMk
    (hasFDerivAt_const C (B j))))).congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    Pi.zero_apply, paramSepRealDerivCLM_apply, frobeniusRealInnerCLM_apply, singlePiCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, inner_zero_right,
    Finset.sum_const_zero, add_zero, zero_add, Function.update_eq_self]
  exact sum_real_inner_single _ j Δ

/-- Partial Fréchet derivative of `paramSepRealSqError` with respect to `C k`. -/
theorem hasFDerivAt_paramSepRealSqError_C [DecidableEq ιC] (k : ιC)
    (hAdm : IsParamSepAdmissible α β γ y μ (ofRealMatrixTuple A)) :
    HasFDerivAt (fun M ↦ paramSepRealSqError α β γ y μ A B (Function.update C k M))
      (frobeniusRealInnerCLM ((paramSepGradC α β γ y μ (ofRealMatrixTuple A)
        (ofRealMatrixTuple B) (ofRealMatrixTuple C) k).map Complex.re)) (C k) := by
  have hbase := hasFDerivAt_paramSepRealSqError A B C hAdm
  rw [← Function.update_eq_self k C] at hbase
  refine (hbase.comp (C k) ((hasFDerivAt_const A (C k)).prodMk ((hasFDerivAt_const B (C k)).prodMk
    (hasFDerivAt_update C k)))).congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply,
    Pi.zero_apply, paramSepRealDerivCLM_apply, frobeniusRealInnerCLM_apply, singlePiCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, inner_zero_right,
    Finset.sum_const_zero, zero_add, Function.update_eq_self]
  exact sum_real_inner_single _ k Δ

private theorem hasGradientAt_of_frobeniusRealInner {m n : Type*} [Fintype m] [Fintype n]
    {f : Matrix m n ℝ → ℝ} {G x : Matrix m n ℝ}
    (h : HasFDerivAt f (frobeniusRealInnerCLM G) x) : HasGradientAt f G x :=
  hasGradientAt_iff_hasFDerivAt.mpr <|
    @HasFDerivAt.of_isLittleO ℝ _ (Matrix m n ℝ) _ frobeniusInnerProductSpace.toNormedSpace ℝ _ _
      f (InnerProductSpace.toDual ℝ (Matrix m n ℝ) G) x
      (by simpa only [InnerProductSpace.toDual_apply_apply, frobeniusRealInnerCLM_apply] using
        h.isLittleO)

/-- Real Frobenius gradient of `paramSepRealSqError` with respect to `A i`. -/
theorem hasGradientAt_paramSepRealSqError_A [DecidableEq ιA] (i : ιA)
    (hAdm : IsParamSepAdmissible α β γ y μ (ofRealMatrixTuple A)) :
    HasGradientAt (fun M ↦ paramSepRealSqError α β γ y μ (Function.update A i M) B C)
      ((paramSepGradA α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
        (ofRealMatrixTuple C) i).map Complex.re) (A i) :=
  hasGradientAt_of_frobeniusRealInner (hasFDerivAt_paramSepRealSqError_A A B C i hAdm)

/-- Real Frobenius gradient of `paramSepRealSqError` with respect to `B j`. -/
theorem hasGradientAt_paramSepRealSqError_B [DecidableEq ιB] (j : ιB)
    (hAdm : IsParamSepAdmissible α β γ y μ (ofRealMatrixTuple A)) :
    HasGradientAt (fun M ↦ paramSepRealSqError α β γ y μ A (Function.update B j M) C)
      ((paramSepGradB α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
        (ofRealMatrixTuple C) j).map Complex.re) (B j) :=
  hasGradientAt_of_frobeniusRealInner (hasFDerivAt_paramSepRealSqError_B A B C j hAdm)

/-- Real Frobenius gradient of `paramSepRealSqError` with respect to `C k`. -/
theorem hasGradientAt_paramSepRealSqError_C [DecidableEq ιC] (k : ιC)
    (hAdm : IsParamSepAdmissible α β γ y μ (ofRealMatrixTuple A)) :
    HasGradientAt (fun M ↦ paramSepRealSqError α β γ y μ A B (Function.update C k M))
      ((paramSepGradC α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
        (ofRealMatrixTuple C) k).map Complex.re) (C k) :=
  hasGradientAt_of_frobeniusRealInner (hasFDerivAt_paramSepRealSqError_C A B C k hAdm)

theorem gradient_paramSepRealSqError_A [DecidableEq ιA] (i : ιA)
    (hAdm : IsParamSepAdmissible α β γ y μ (ofRealMatrixTuple A)) :
    gradient (fun M ↦ paramSepRealSqError α β γ y μ (Function.update A i M) B C) (A i) =
      (paramSepGradA α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
        (ofRealMatrixTuple C) i).map Complex.re :=
  (hasGradientAt_paramSepRealSqError_A A B C i hAdm).gradient

theorem gradient_paramSepRealSqError_B [DecidableEq ιB] (j : ιB)
    (hAdm : IsParamSepAdmissible α β γ y μ (ofRealMatrixTuple A)) :
    gradient (fun M ↦ paramSepRealSqError α β γ y μ A (Function.update B j M) C) (B j) =
      (paramSepGradB α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
        (ofRealMatrixTuple C) j).map Complex.re :=
  (hasGradientAt_paramSepRealSqError_B A B C j hAdm).gradient

theorem gradient_paramSepRealSqError_C [DecidableEq ιC] (k : ιC)
    (hAdm : IsParamSepAdmissible α β γ y μ (ofRealMatrixTuple A)) :
    gradient (fun M ↦ paramSepRealSqError α β γ y μ A B (Function.update C k M)) (C k) =
      (paramSepGradC α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
        (ofRealMatrixTuple C) k).map Complex.re :=
  (hasGradientAt_paramSepRealSqError_C A B C k hAdm).gradient
end RealPartials
end IntegralFDeriv
end Calculus

/-! ### Section 7: Conjugation Symmetry and Realness of Complex Gradients -/
section ConjSymmetry
variable {P ιA ιB ιC r nIn nOut : Type*}

/-- Conjugation symmetry of `(α, β, γ, y, μ)` under an involutive star operation `p ↦ star p`. -/
structure IsConjSymmetricParamSep [MeasurableSpace P] [InvolutiveStar P]
    (α : ιA → P → ℂ) (β : ιB → P → ℂ) (γ : ιC → P → ℂ)
    (y : P → Matrix nOut nIn ℂ) (μ : Measure P) : Prop where
  measurePreserving_star : MeasurePreserving (star : P → P) μ μ
  ae_y_star : ∀ᵐ p ∂μ, y (star p) = (y p).map star
  ae_alpha_star : ∀ i, ∀ᵐ p ∂μ, α i (star p) = star (α i p)
  ae_beta_star : ∀ j, ∀ᵐ p ∂μ, β j (star p) = star (β j p)
  ae_gamma_star : ∀ k, ∀ᵐ p ∂μ, γ k (star p) = star (γ k p)

@[simp] theorem isConjSymmetricParamSep_iff [MeasurableSpace P] [InvolutiveStar P]
    (α : ιA → P → ℂ) (β : ιB → P → ℂ) (γ : ιC → P → ℂ) (y : P → Matrix nOut nIn ℂ) (μ : Measure P) :
    IsConjSymmetricParamSep α β γ y μ ↔ MeasurePreserving (star : P → P) μ μ ∧
      (∀ᵐ p ∂μ, y (star p) = (y p).map star) ∧ (∀ i, ∀ᵐ p ∂μ, α i (star p) = star (α i p)) ∧
      (∀ j, ∀ᵐ p ∂μ, β j (star p) = star (β j p)) ∧ (∀ k, ∀ᵐ p ∂μ, γ k (star p) = star (γ k p)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- On a real parameter domain (`[TrivialStar P]`), conjugation symmetry reduces to a.e.
real-valued weights and target. -/
theorem IsConjSymmetricParamSep.of_trivialStar [MeasurableSpace P] [InvolutiveStar P]
    [TrivialStar P] {α : ιA → P → ℂ} {β : ιB → P → ℂ} {γ : ιC → P → ℂ} {y : P → Matrix nOut nIn ℂ}
    {μ : Measure P} (hy : ∀ᵐ p ∂μ, (y p).map star = y p) (hα : ∀ i, ∀ᵐ p ∂μ, star (α i p) = α i p)
    (hβ : ∀ j, ∀ᵐ p ∂μ, star (β j p) = β j p) (hγ : ∀ k, ∀ᵐ p ∂μ, star (γ k p) = γ k p) :
    IsConjSymmetricParamSep α β γ y μ :=
  ⟨by simpa only [show (star : P → P) = id from funext star_trivial] using MeasurePreserving.id μ,
    hy.mono fun _ hp ↦ by rw [star_trivial, hp],
    fun i ↦ (hα i).mono fun _ hp ↦ by rw [star_trivial, hp],
    fun j ↦ (hβ j).mono fun _ hp ↦ by rw [star_trivial, hp],
    fun k ↦ (hγ k).mono fun _ hp ↦ by rw [star_trivial, hp]⟩

/-- Product-domain constructor for `IsConjSymmetricParamSep` on `P₁ × P₂` with `μ₁.prod μ₂`. -/
theorem IsConjSymmetricParamSep.prod {P₁ P₂ : Type*} [MeasurableSpace P₁] [MeasurableSpace P₂]
    [InvolutiveStar P₁] [InvolutiveStar P₂] {μ₁ : Measure P₁} {μ₂ : Measure P₂}
    [SFinite μ₁] [SFinite μ₂] (hmp₁ : MeasurePreserving (star : P₁ → P₁) μ₁ μ₁)
    (hmp₂ : MeasurePreserving (star : P₂ → P₂) μ₂ μ₂) {α : ιA → P₁ × P₂ → ℂ} {β : ιB → P₁ × P₂ → ℂ}
    {γ : ιC → P₁ × P₂ → ℂ} {y : P₁ × P₂ → Matrix nOut nIn ℂ}
    (hy : ∀ᵐ p ∂(μ₁.prod μ₂), y (star p) = (y p).map star)
    (hα : ∀ i, ∀ᵐ p ∂(μ₁.prod μ₂), α i (star p) = star (α i p))
    (hβ : ∀ j, ∀ᵐ p ∂(μ₁.prod μ₂), β j (star p) = star (β j p))
    (hγ : ∀ k, ∀ᵐ p ∂(μ₁.prod μ₂), γ k (star p) = star (γ k p)) :
    IsConjSymmetricParamSep α β γ y (μ₁.prod μ₂) := ⟨hmp₁.prod hmp₂, hy, hα, hβ, hγ⟩

section RealnessHelpers
/-- Local Frobenius topology instance for `Matrix m n α` inside realness proofs. -/
local instance (priority := 2000) frobeniusTopRealness {m n α : Type*} [Fintype m]
    [Fintype n] [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := α)).toUniformSpace.toTopologicalSpace

private def conjMatrixCLE {m n : Type*} [Fintype m] [Fintype n] : Matrix m n ℂ ≃L[ℝ] Matrix m n ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := (·.map star), invFun := (·.map star), left_inv := fun _ ↦ by ext a b; simp
      right_inv := fun _ ↦ by ext a b; simp, map_add' := fun _ _ ↦ by ext a b; simp
      map_smul' := fun _ _ ↦ by ext a b; simp [Complex.real_smul] }

private theorem integral_map_star_eq_self [MeasurableSpace P] [InvolutiveStar P]
    {m n : Type*} [Fintype m] [Fintype n] {μ : Measure P}
    (hmp : MeasurePreserving (star : P → P) μ μ) {f : P → Matrix m n ℂ}
    (hf : ∀ᵐ p ∂μ, f (star p) = (f p).map star) : (∫ p, f p ∂μ).map star = ∫ p, f p ∂μ := by
  let e : P ≃ᵐ P :=
    { toFun := star, invFun := star, left_inv := star_star, right_inv := star_star,
      measurable_toFun := hmp.measurable, measurable_invFun := hmp.measurable }
  have h1 : (∫ p, f p ∂μ).map star = ∫ p, (f p).map star ∂μ :=
    (conjMatrixCLE.integral_comp_comm f).symm
  rw [h1, ← integral_congr_ae hf]; exact hmp.integral_comp' (f := e) f
end RealnessHelpers

private theorem map_star_nonsing_inv [Fintype r] [DecidableEq r] (M : Matrix r r ℂ) :
    (M⁻¹).map star = (M.map star)⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  have hdet : (M.map star).det = star M.det := ((starRingEnd ℂ).map_det M).symm
  have hadj : (M.map star).adjugate = M.adjugate.map star := ((starRingEnd ℂ).map_adjugate M).symm
  ext a b; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hdet, hadj]
  simp only [Complex.star_def, map_mul, map_inv₀]

private theorem map_star_matrix_mul {l m n : Type*} [Fintype m] (M : Matrix l m ℂ)
    (N : Matrix m n ℂ) : (M * N).map star = M.map star * N.map star := by
  ext a b; simp [Matrix.mul_apply, map_sum, map_mul]

private theorem map_star_conjTranspose {m n : Type*} (M : Matrix m n ℂ) :
    (Mᴴ).map star = (M.map star)ᴴ := by ext a b; simp [Matrix.conjTranspose_apply]

private theorem map_star_sub {m n : Type*} (M N : Matrix m n ℂ) :
    (M - N).map star = M.map star - N.map star := by ext a b; simp

private theorem map_star_smul {m n : Type*} (c : ℂ) (M : Matrix m n ℂ) :
    (c • M).map star = star c • M.map star := by ext a b; simp

private theorem im_eq_zero_of_map_star_eq {m n : Type*} {G : Matrix m n ℂ}
    (h : G.map star = G) (a : m) (b : n) : (G a b).im = 0 := by
  have hi := congrArg Complex.im (congrFun (congrFun h a) b)
  simp only [Matrix.map_apply, Complex.star_def, Complex.conj_im] at hi; linarith

private theorem map_re_ofReal_of_map_star_eq {m n : Type*} {G : Matrix m n ℂ}
    (h : G.map star = G) : (G.map Complex.re).map Complex.ofReal = G := by
  ext a b; exact Complex.ext (by simp) (by simp [im_eq_zero_of_map_star_eq h a b])

section Realness
variable [MeasurableSpace P] [InvolutiveStar P] [Fintype ιA] [Fintype ιB] [Fintype ιC]
  [Fintype r] [DecidableEq r] [Fintype nIn] [Fintype nOut]
  {α : ιA → P → ℂ} {β : ιB → P → ℂ} {γ : ιC → P → ℂ} {y : P → Matrix nOut nIn ℂ} {μ : Measure P}
  (A : ιA → Matrix r r ℝ) (B : ιB → Matrix r nIn ℝ) (C : ιC → Matrix nOut r ℝ)

private theorem ae_assemble_star {ι m n : Type*} [Fintype ι] {w : ι → P → ℂ}
    (hw : ∀ i, ∀ᵐ p ∂μ, w i (star p) = star (w i p)) (M : ι → Matrix m n ℝ) :
    ∀ᵐ p ∂μ, paramSepAssemble w (ofRealMatrixTuple M) (star p) =
      (paramSepAssemble w (ofRealMatrixTuple M) p).map star := by
  filter_upwards [ae_all_iff.mpr hw] with p hp
  rw [map_star_paramSepAssemble_ofRealMatrixTuple]; ext a b; simp [paramSepAssemble_apply, hp]

omit [Fintype nIn] [Fintype nOut] in
private theorem ae_states_output_star (hSym : IsConjSymmetricParamSep α β γ y μ) :
    ∀ᵐ p ∂μ, paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) (star p) =
      (paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) p).map star ∧
    paramSepDualState α γ (ofRealMatrixTuple A) (ofRealMatrixTuple C) (star p) =
      (paramSepDualState α γ (ofRealMatrixTuple A) (ofRealMatrixTuple C) p).map star ∧
    paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C)
      (star p) = (paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
        (ofRealMatrixTuple C) p).map star := by
  filter_upwards [ae_assemble_star hSym.ae_alpha_star A, ae_assemble_star hSym.ae_beta_star B,
    ae_assemble_star hSym.ae_gamma_star C] with p hA hB hC
  have hst : paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) (star p) =
      (paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) p).map star := by
    rw [paramSepState_def, paramSepState_def, hA, hB, map_star_matrix_mul, map_star_nonsing_inv]
  have hd : paramSepDualState α γ (ofRealMatrixTuple A) (ofRealMatrixTuple C) (star p) =
      (paramSepDualState α γ (ofRealMatrixTuple A) (ofRealMatrixTuple C) p).map star := by
    rw [paramSepDualState_def, paramSepDualState_def, hA, hC, map_star_matrix_mul,
      map_star_nonsing_inv, map_star_conjTranspose, map_star_conjTranspose]
  exact ⟨hst, hd, by rw [paramSepOutput_def, paramSepOutput_def, hC, hst, map_star_matrix_mul]⟩

/-- Under conjugation symmetry, `paramSepGradC` at lifted real matrices is fixed by conjugation. -/
theorem paramSepGradC_real_map_star (hSym : IsConjSymmetricParamSep α β γ y μ) (k : ιC) :
    (paramSepGradC α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) k).map star = paramSepGradC α β γ y μ (ofRealMatrixTuple A)
      (ofRealMatrixTuple B) (ofRealMatrixTuple C) k := by
  rw [paramSepGradC_def, map_star_smul, show star (2 : ℂ) = 2 from by simp]; congr 1
  refine integral_map_star_eq_self hSym.measurePreserving_star ?_
  filter_upwards [ae_states_output_star A B C hSym, hSym.ae_y_star, hSym.ae_gamma_star k]
    with _ ⟨hx, _, hyh⟩ hy hγ
  rw [hγ, star_star, map_star_smul, map_star_matrix_mul, map_star_sub, map_star_conjTranspose,
    hyh, hy, hx, star_star]

/-- Under conjugation symmetry, `paramSepGradB` at lifted real matrices is fixed by conjugation. -/
theorem paramSepGradB_real_map_star (hSym : IsConjSymmetricParamSep α β γ y μ) (j : ιB) :
    (paramSepGradB α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) j).map star = paramSepGradB α β γ y μ (ofRealMatrixTuple A)
      (ofRealMatrixTuple B) (ofRealMatrixTuple C) j := by
  rw [paramSepGradB_def, map_star_smul, show star (2 : ℂ) = 2 from by simp]; congr 1
  refine integral_map_star_eq_self hSym.measurePreserving_star ?_
  filter_upwards [ae_states_output_star A B C hSym, hSym.ae_y_star, hSym.ae_beta_star j]
    with _ ⟨_, hxd, hyh⟩ hy hβ
  rw [hβ, star_star, map_star_smul, map_star_matrix_mul, map_star_sub, hxd, hyh, hy, star_star]

/-- Under conjugation symmetry, `paramSepGradA` at lifted real matrices is fixed by conjugation. -/
theorem paramSepGradA_real_map_star (hSym : IsConjSymmetricParamSep α β γ y μ) (i : ιA) :
    (paramSepGradA α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) i).map star = paramSepGradA α β γ y μ (ofRealMatrixTuple A)
      (ofRealMatrixTuple B) (ofRealMatrixTuple C) i := by
  rw [paramSepGradA_def, map_star_smul, show star (-2 : ℂ) = -2 from by simp]; congr 1
  refine integral_map_star_eq_self hSym.measurePreserving_star ?_
  filter_upwards [ae_states_output_star A B C hSym, hSym.ae_y_star, hSym.ae_alpha_star i]
    with _ ⟨hx, hxd, hyh⟩ hy hα
  rw [hα, star_star, map_star_smul, map_star_matrix_mul, map_star_matrix_mul, map_star_sub,
    map_star_conjTranspose, hxd, hyh, hy, hx, star_star]

theorem im_paramSepGradC_real (hSym : IsConjSymmetricParamSep α β γ y μ) (k : ιC) (a : nOut)
    (b : r) : (paramSepGradC α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) k a b).im = 0 :=
  im_eq_zero_of_map_star_eq (paramSepGradC_real_map_star A B C hSym k) a b

theorem im_paramSepGradB_real (hSym : IsConjSymmetricParamSep α β γ y μ) (j : ιB) (a : r)
    (b : nIn) : (paramSepGradB α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) j a b).im = 0 :=
  im_eq_zero_of_map_star_eq (paramSepGradB_real_map_star A B C hSym j) a b

theorem im_paramSepGradA_real (hSym : IsConjSymmetricParamSep α β γ y μ) (i : ιA) (a b : r) :
    (paramSepGradA α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) i a b).im = 0 :=
  im_eq_zero_of_map_star_eq (paramSepGradA_real_map_star A B C hSym i) a b

/-- Under conjugation symmetry, `paramSepGradC` equals its entrywise real part lifted to `ℂ`. -/
theorem paramSepGradC_real_map_re_ofReal (hSym : IsConjSymmetricParamSep α β γ y μ) (k : ιC) :
    ((paramSepGradC α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) k).map Complex.re).map Complex.ofReal = paramSepGradC α β γ y μ
      (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) k :=
  map_re_ofReal_of_map_star_eq (paramSepGradC_real_map_star A B C hSym k)

/-- Under conjugation symmetry, `paramSepGradB` equals its entrywise real part lifted to `ℂ`. -/
theorem paramSepGradB_real_map_re_ofReal (hSym : IsConjSymmetricParamSep α β γ y μ) (j : ιB) :
    ((paramSepGradB α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) j).map Complex.re).map Complex.ofReal = paramSepGradB α β γ y μ
      (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) j :=
  map_re_ofReal_of_map_star_eq (paramSepGradB_real_map_star A B C hSym j)

/-- Under conjugation symmetry, `paramSepGradA` equals its entrywise real part lifted to `ℂ`. -/
theorem paramSepGradA_real_map_re_ofReal (hSym : IsConjSymmetricParamSep α β γ y μ) (i : ιA) :
    ((paramSepGradA α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) i).map Complex.re).map Complex.ofReal = paramSepGradA α β γ y μ
      (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) i :=
  map_re_ofReal_of_map_star_eq (paramSepGradA_real_map_star A B C hSym i)

theorem paramSepGradC_eq_integral_star_arg (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ)
    (C : ιC → Matrix nOut r ℂ) (hSym : IsConjSymmetricParamSep α β γ y μ) (k : ιC) :
    paramSepGradC α β γ y μ A B C k = (2 : ℂ) • ∫ p, (γ k (star p)) •
      ((paramSepOutput α β γ A B C p - y p) * (paramSepState α β A B p)ᴴ) ∂μ := by
  rw [paramSepGradC_def]; congr 1
  exact integral_congr_ae <| (hSym.ae_gamma_star k).mono fun _ hp ↦ by dsimp only; rw [hp]

theorem paramSepGradB_eq_integral_star_arg (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ)
    (C : ιC → Matrix nOut r ℂ) (hSym : IsConjSymmetricParamSep α β γ y μ) (j : ιB) :
    paramSepGradB α β γ y μ A B C j = (2 : ℂ) • ∫ p, (β j (star p)) •
      (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p)) ∂μ := by
  rw [paramSepGradB_def]; congr 1
  exact integral_congr_ae <| (hSym.ae_beta_star j).mono fun _ hp ↦ by dsimp only; rw [hp]

theorem paramSepGradA_eq_integral_star_arg (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ)
    (C : ιC → Matrix nOut r ℂ) (hSym : IsConjSymmetricParamSep α β γ y μ) (i : ιA) :
    paramSepGradA α β γ y μ A B C i = (-2 : ℂ) • ∫ p, (α i (star p)) • (paramSepDualState α γ A C p
      * (paramSepOutput α β γ A B C p - y p) * (paramSepState α β A B p)ᴴ) ∂μ := by
  rw [paramSepGradA_def]; congr 1
  exact integral_congr_ae <| (hSym.ae_alpha_star i).mono fun _ hp ↦ by dsimp only; rw [hp]
end Realness
end ConjSymmetry

/-! ### Section 8: First-Order Optimality Conditions at Local Minimizers -/
section Optimality
variable {P ιA ιB ιC r nIn nOut : Type*} [MeasurableSpace P] [Fintype ιA] [Fintype ιB]
  [Fintype ιC] [Fintype r] [DecidableEq r] [Fintype nIn] [Fintype nOut]
  {α : ιA → P → ℂ} {β : ιB → P → ℂ} {γ : ιC → P → ℂ} {y : P → Matrix nOut nIn ℂ} {μ : Measure P}

private theorem eq_zero_of_re_inner_self_zero {m n : Type*} [Fintype m] [Fintype n]
    {G : Matrix m n ℂ} (h : Complex.re ⟪G, G⟫_ℂ = 0) : G = 0 := by
  have h1 : ⟪G, G⟫_ℂ = (‖G‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K G
  rw [h1, ← Complex.ofReal_pow, Complex.ofReal_re] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

private theorem eq_zero_of_real_smul_map_re_zero {m n : Type*} {c : ℝ} (hc : c ≠ 0)
    {M : Matrix m n ℂ} (h : ((c : ℂ) • M).map Complex.re = 0) : M.map Complex.re = 0 := by
  ext a b; have hab : ((c : ℂ) * M a b).re = 0 := congrFun (congrFun h a) b
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hab
  exact (mul_eq_zero.mp hab).resolve_left hc

private theorem integral_eq_of_sub_zero {m n : Type*} [Fintype m] [Fintype n]
    {f g h : P → Matrix m n ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ p, h p = f p - g p) (hz : ∫ p, h p ∂μ = 0) : ∫ p, g p ∂μ = ∫ p, f p ∂μ := by
  have h1 : ∫ p, f p ∂μ - ∫ p, g p ∂μ = 0 := by
    rw [← integral_sub hf hg, ← integral_congr_ae (Eventually.of_forall hfg)]; exact hz
  exact (sub_eq_zero.mp h1).symm

section ComplexMin
variable {A : ιA → Matrix r r ℂ} {B : ιB → Matrix r nIn ℂ} {C : ιC → Matrix nOut r ℂ}
  (hAdm : IsParamSepAdmissible α β γ y μ A)
  (hmin : IsLocalMin (fun X : (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) ×
    (ιC → Matrix nOut r ℂ) ↦ paramSepSqError α β γ y μ X.1 X.2.1 X.2.2) (A, B, C))
include hAdm hmin

/-- At a complex local minimizer, `paramSepGradA = 0`. -/
theorem paramSepGradA_eq_zero_of_isLocalMin (i : ιA) : paramSepGradA α β γ y μ A B C i = 0 := by
  classical
  have h0 := congrArg (fun L ↦ L (Pi.single i (paramSepGradA α β γ y μ A B C i), 0, 0))
    (hmin.hasFDerivAt_eq_zero (hasFDerivAt_paramSepSqError A B C hAdm))
  simp only [paramSepDerivCLM_apply, zero_apply, Pi.zero_apply, inner_zero_right, Complex.zero_re,
    Finset.sum_const_zero, add_zero, sum_re_inner_single] at h0
  exact eq_zero_of_re_inner_self_zero h0

/-- At a complex local minimizer, `paramSepGradB = 0`. -/
theorem paramSepGradB_eq_zero_of_isLocalMin (j : ιB) : paramSepGradB α β γ y μ A B C j = 0 := by
  classical
  have h0 := congrArg (fun L ↦ L (0, Pi.single j (paramSepGradB α β γ y μ A B C j), 0))
    (hmin.hasFDerivAt_eq_zero (hasFDerivAt_paramSepSqError A B C hAdm))
  simp only [paramSepDerivCLM_apply, zero_apply, Pi.zero_apply, inner_zero_right, Complex.zero_re,
    Finset.sum_const_zero, add_zero, zero_add, sum_re_inner_single] at h0
  exact eq_zero_of_re_inner_self_zero h0

/-- At a complex local minimizer, `paramSepGradC = 0`. -/
theorem paramSepGradC_eq_zero_of_isLocalMin (k : ιC) : paramSepGradC α β γ y μ A B C k = 0 := by
  classical
  have h0 := congrArg (fun L ↦ L (0, 0, Pi.single k (paramSepGradC α β γ y μ A B C k)))
    (hmin.hasFDerivAt_eq_zero (hasFDerivAt_paramSepSqError A B C hAdm))
  simp only [paramSepDerivCLM_apply, zero_apply, Pi.zero_apply, inner_zero_right, Complex.zero_re,
    Finset.sum_const_zero, zero_add, sum_re_inner_single] at h0
  exact eq_zero_of_re_inner_self_zero h0

/-- Unconditional complex `C`-integral stationarity at a local minimizer. -/
theorem integral_gradC_eq_zero_of_isLocalMin (k : ιC) : ∫ p, (star (γ k p)) •
    ((paramSepOutput α β γ A B C p - y p) * (paramSepState α β A B p)ᴴ) ∂μ = 0 :=
  (smul_eq_zero.mp (paramSepGradC_eq_zero_of_isLocalMin hAdm hmin k)).resolve_left (by norm_num)

/-- Unconditional complex `B`-integral stationarity at a local minimizer. -/
theorem integral_gradB_eq_zero_of_isLocalMin (j : ιB) : ∫ p, (star (β j p)) •
    (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p)) ∂μ = 0 :=
  (smul_eq_zero.mp (paramSepGradB_eq_zero_of_isLocalMin hAdm hmin j)).resolve_left (by norm_num)

/-- Unconditional complex `A`-integral stationarity at a local minimizer. -/
theorem integral_gradA_eq_zero_of_isLocalMin (i : ιA) : ∫ p, (star (α i p)) •
    (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p) *
      (paramSepState α β A B p)ᴴ) ∂μ = 0 :=
  (smul_eq_zero.mp (paramSepGradA_eq_zero_of_isLocalMin hAdm hmin i)).resolve_left (by norm_num)

theorem integral_weighted_target_mul_state_conjTranspose_eq_output (k : ιC) :
    ∫ p, (star (γ k p)) • (y p * (paramSepState α β A B p)ᴴ) ∂μ =
      ∫ p, (star (γ k p)) • (paramSepOutput α β γ A B C p * (paramSepState α β A B p)ᴴ) ∂μ :=
  integral_eq_of_sub_zero (integrable_weighted_output_mul_state_conjTranspose B C k hAdm)
    (integrable_weighted_target_mul_state_conjTranspose B k hAdm)
    (fun _ ↦ by simp [Matrix.sub_mul, smul_sub]) (integral_gradC_eq_zero_of_isLocalMin hAdm hmin k)

theorem integral_weighted_dualState_mul_target_eq_output (j : ιB) :
    ∫ p, (star (β j p)) • (paramSepDualState α γ A C p * y p) ∂μ =
      ∫ p, (star (β j p)) • (paramSepDualState α γ A C p * paramSepOutput α β γ A B C p) ∂μ :=
  integral_eq_of_sub_zero (integrable_weighted_dualState_mul_output B C j hAdm)
    (integrable_weighted_dualState_mul_target C j hAdm)
    (fun _ ↦ by simp [Matrix.mul_sub, smul_sub]) (integral_gradB_eq_zero_of_isLocalMin hAdm hmin j)

theorem integral_weighted_dualState_mul_target_mul_state_conjTranspose_eq_output (i : ιA) :
    ∫ p, (star (α i p)) • (paramSepDualState α γ A C p * y p * (paramSepState α β A B p)ᴴ) ∂μ =
      ∫ p, (star (α i p)) • (paramSepDualState α γ A C p * paramSepOutput α β γ A B C p *
        (paramSepState α β A B p)ᴴ) ∂μ :=
  integral_eq_of_sub_zero
    (integrable_weighted_dualState_mul_output_mul_state_conjTranspose B C i hAdm)
    (integrable_weighted_dualState_mul_target_mul_state_conjTranspose B C i hAdm)
    (fun _ ↦ by simp [Matrix.mul_sub, Matrix.sub_mul, smul_sub])
    (integral_gradA_eq_zero_of_isLocalMin hAdm hmin i)
end ComplexMin

section RealMin
variable {A : ιA → Matrix r r ℝ} {B : ιB → Matrix r nIn ℝ} {C : ιC → Matrix nOut r ℝ}
  (hAdm : IsParamSepAdmissible α β γ y μ (ofRealMatrixTuple A))
  (hmin : IsLocalMin (fun X : (ιA → Matrix r r ℝ) × (ιB → Matrix r nIn ℝ) ×
    (ιC → Matrix nOut r ℝ) ↦ paramSepRealSqError α β γ y μ X.1 X.2.1 X.2.2) (A, B, C))
include hAdm hmin

/-- At a real local minimizer, the entrywise real part of `paramSepGradA` vanishes. -/
theorem re_paramSepGradA_eq_zero_of_isLocalMin_real (i : ιA) :
    (paramSepGradA α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) i).map Complex.re = 0 := by
  classical
  set G := (paramSepGradA α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
    (ofRealMatrixTuple C) i).map Complex.re
  have h0 := congrArg (fun L ↦ L (Pi.single i G, 0, 0))
    (hmin.hasFDerivAt_eq_zero (hasFDerivAt_paramSepRealSqError A B C hAdm))
  simp only [paramSepRealDerivCLM_apply, zero_apply, Pi.zero_apply, inner_zero_right,
    Finset.sum_const_zero, add_zero, sum_real_inner_single] at h0
  exact inner_self_eq_zero.mp h0

/-- At a real local minimizer, the entrywise real part of `paramSepGradB` vanishes. -/
theorem re_paramSepGradB_eq_zero_of_isLocalMin_real (j : ιB) :
    (paramSepGradB α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) j).map Complex.re = 0 := by
  classical
  set G := (paramSepGradB α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
    (ofRealMatrixTuple C) j).map Complex.re
  have h0 := congrArg (fun L ↦ L (0, Pi.single j G, 0))
    (hmin.hasFDerivAt_eq_zero (hasFDerivAt_paramSepRealSqError A B C hAdm))
  simp only [paramSepRealDerivCLM_apply, zero_apply, Pi.zero_apply, inner_zero_right,
    Finset.sum_const_zero, add_zero, zero_add, sum_real_inner_single] at h0
  exact inner_self_eq_zero.mp h0

/-- At a real local minimizer, the entrywise real part of `paramSepGradC` vanishes. -/
theorem re_paramSepGradC_eq_zero_of_isLocalMin_real (k : ιC) :
    (paramSepGradC α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) k).map Complex.re = 0 := by
  classical
  set G := (paramSepGradC α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
    (ofRealMatrixTuple C) k).map Complex.re
  have h0 := congrArg (fun L ↦ L (0, 0, Pi.single k G))
    (hmin.hasFDerivAt_eq_zero (hasFDerivAt_paramSepRealSqError A B C hAdm))
  simp only [paramSepRealDerivCLM_apply, zero_apply, Pi.zero_apply, inner_zero_right,
    Finset.sum_const_zero, zero_add, sum_real_inner_single] at h0
  exact inner_self_eq_zero.mp h0

/-- Real-part `C`-integral stationarity at a general real local minimizer. -/
theorem re_integral_gradC_eq_zero_of_isLocalMin_real (k : ιC) :
    (∫ p, (star (γ k p)) • ((paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) p - y p) * (paramSepState α β (ofRealMatrixTuple A)
      (ofRealMatrixTuple B) p)ᴴ) ∂μ).map Complex.re = 0 :=
  eq_zero_of_real_smul_map_re_zero (c := 2) (by norm_num) <| by
    simpa [paramSepGradC_def] using re_paramSepGradC_eq_zero_of_isLocalMin_real hAdm hmin k

/-- Real-part `B`-integral stationarity at a general real local minimizer. -/
theorem re_integral_gradB_eq_zero_of_isLocalMin_real (j : ιB) :
    (∫ p, (star (β j p)) • (paramSepDualState α γ (ofRealMatrixTuple A) (ofRealMatrixTuple C) p *
      (paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
        (ofRealMatrixTuple C) p - y p)) ∂μ).map Complex.re = 0 :=
  eq_zero_of_real_smul_map_re_zero (c := 2) (by norm_num) <| by
    simpa [paramSepGradB_def] using re_paramSepGradB_eq_zero_of_isLocalMin_real hAdm hmin j

/-- Real-part `A`-integral stationarity at a general real local minimizer. -/
theorem re_integral_gradA_eq_zero_of_isLocalMin_real (i : ιA) :
    (∫ p, (star (α i p)) • (paramSepDualState α γ (ofRealMatrixTuple A) (ofRealMatrixTuple C) p *
      (paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) p -
        y p) * (paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) p)ᴴ) ∂μ).map
      Complex.re = 0 :=
  eq_zero_of_real_smul_map_re_zero (c := -2) (by norm_num) <| by
    simpa [paramSepGradA_def] using re_paramSepGradA_eq_zero_of_isLocalMin_real hAdm hmin i

section ConjSymmMin
variable [InvolutiveStar P] (hSym : IsConjSymmetricParamSep α β γ y μ)
include hSym

/-- Full complex `paramSepGradA = 0` for a conjugation-symmetric real local minimizer. -/
theorem paramSepGradA_eq_zero_of_isLocalMin_real_of_conjSymmetric (i : ιA) :
    paramSepGradA α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) i =
      0 := by
  rw [← paramSepGradA_real_map_re_ofReal A B C hSym i,
    re_paramSepGradA_eq_zero_of_isLocalMin_real hAdm hmin i]; ext a b; simp

/-- Full complex `paramSepGradB = 0` for a conjugation-symmetric real local minimizer. -/
theorem paramSepGradB_eq_zero_of_isLocalMin_real_of_conjSymmetric (j : ιB) :
    paramSepGradB α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) j =
      0 := by
  rw [← paramSepGradB_real_map_re_ofReal A B C hSym j,
    re_paramSepGradB_eq_zero_of_isLocalMin_real hAdm hmin j]; ext a b; simp

/-- Full complex `paramSepGradC = 0` for a conjugation-symmetric real local minimizer. -/
theorem paramSepGradC_eq_zero_of_isLocalMin_real_of_conjSymmetric (k : ιC) :
    paramSepGradC α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) k =
      0 := by
  rw [← paramSepGradC_real_map_re_ofReal A B C hSym k,
    re_paramSepGradC_eq_zero_of_isLocalMin_real hAdm hmin k]; ext a b; simp

/-- Full complex `C`-integral stationarity for a conjugation-symmetric real local minimizer. -/
theorem integral_gradC_eq_zero_of_isLocalMin_real_of_conjSymmetric (k : ιC) :
    ∫ p, (star (γ k p)) • ((paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) p - y p) * (paramSepState α β (ofRealMatrixTuple A)
      (ofRealMatrixTuple B) p)ᴴ) ∂μ = 0 :=
  (smul_eq_zero.mp (paramSepGradC_eq_zero_of_isLocalMin_real_of_conjSymmetric hAdm hmin hSym k)
    ).resolve_left (by norm_num)

/-- Full complex `B`-integral stationarity for a conjugation-symmetric real local minimizer. -/
theorem integral_gradB_eq_zero_of_isLocalMin_real_of_conjSymmetric (j : ιB) :
    ∫ p, (star (β j p)) • (paramSepDualState α γ (ofRealMatrixTuple A) (ofRealMatrixTuple C) p *
      (paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
        (ofRealMatrixTuple C) p - y p)) ∂μ = 0 :=
  (smul_eq_zero.mp (paramSepGradB_eq_zero_of_isLocalMin_real_of_conjSymmetric hAdm hmin hSym j)
    ).resolve_left (by norm_num)

/-- Full complex `A`-integral stationarity for a conjugation-symmetric real local minimizer. -/
theorem integral_gradA_eq_zero_of_isLocalMin_real_of_conjSymmetric (i : ιA) :
    ∫ p, (star (α i p)) • (paramSepDualState α γ (ofRealMatrixTuple A) (ofRealMatrixTuple C) p *
      (paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) p -
        y p) * (paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) p)ᴴ) ∂μ = 0 :=
  (smul_eq_zero.mp (paramSepGradA_eq_zero_of_isLocalMin_real_of_conjSymmetric hAdm hmin hSym i)
    ).resolve_left (by norm_num)

/-- Interpolatory `C`-equation with `γ k (star p)` at a conjugation-symmetric real minimizer. -/
theorem integral_star_arg_target_mul_state_conjTranspose_eq_output (k : ιC) :
    ∫ p, (γ k (star p)) • (y p * (paramSepState α β (ofRealMatrixTuple A)
      (ofRealMatrixTuple B) p)ᴴ) ∂μ = ∫ p, (γ k (star p)) • (paramSepOutput α β γ
      (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) p *
      (paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) p)ᴴ) ∂μ := by
  have heq := integral_eq_of_sub_zero
    (integrable_weighted_output_mul_state_conjTranspose (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) k hAdm)
    (integrable_weighted_target_mul_state_conjTranspose (ofRealMatrixTuple B) k hAdm)
    (fun _ ↦ by simp [Matrix.sub_mul, smul_sub])
    (integral_gradC_eq_zero_of_isLocalMin_real_of_conjSymmetric hAdm hmin hSym k)
  have hL : ∫ p, (γ k (star p)) • (y p * (paramSepState α β (ofRealMatrixTuple A)
      (ofRealMatrixTuple B) p)ᴴ) ∂μ =
      ∫ p, (star (γ k p)) • (y p * (paramSepState α β (ofRealMatrixTuple A)
        (ofRealMatrixTuple B) p)ᴴ) ∂μ :=
    integral_congr_ae <| (hSym.ae_gamma_star k).mono fun _ hp ↦ by dsimp only; rw [hp]
  have hR : ∫ p, (γ k (star p)) • (paramSepOutput α β γ (ofRealMatrixTuple A)
      (ofRealMatrixTuple B) (ofRealMatrixTuple C) p *
      (paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) p)ᴴ) ∂μ =
      ∫ p, (star (γ k p)) • (paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
        (ofRealMatrixTuple C) p *
        (paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) p)ᴴ) ∂μ :=
    integral_congr_ae <| (hSym.ae_gamma_star k).mono fun _ hp ↦ by dsimp only; rw [hp]
  rw [hL, hR]; exact heq

/-- Interpolatory `B`-equation with `β j (star p)` at a conjugation-symmetric real minimizer. -/
theorem integral_star_arg_dualState_mul_target_eq_output (j : ιB) :
    ∫ p, (β j (star p)) • (paramSepDualState α γ (ofRealMatrixTuple A) (ofRealMatrixTuple C) p *
      y p) ∂μ = ∫ p, (β j (star p)) • (paramSepDualState α γ (ofRealMatrixTuple A)
      (ofRealMatrixTuple C) p * paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
        (ofRealMatrixTuple C) p) ∂μ := by
  have heq := integral_eq_of_sub_zero
    (integrable_weighted_dualState_mul_output (ofRealMatrixTuple B) (ofRealMatrixTuple C) j hAdm)
    (integrable_weighted_dualState_mul_target (ofRealMatrixTuple C) j hAdm)
    (fun _ ↦ by simp [Matrix.mul_sub, smul_sub])
    (integral_gradB_eq_zero_of_isLocalMin_real_of_conjSymmetric hAdm hmin hSym j)
  have hL : ∫ p, (β j (star p)) • (paramSepDualState α γ (ofRealMatrixTuple A)
      (ofRealMatrixTuple C) p * y p) ∂μ =
      ∫ p, (star (β j p)) • (paramSepDualState α γ (ofRealMatrixTuple A)
        (ofRealMatrixTuple C) p * y p) ∂μ :=
    integral_congr_ae <| (hSym.ae_beta_star j).mono fun _ hp ↦ by dsimp only; rw [hp]
  have hR : ∫ p, (β j (star p)) • (paramSepDualState α γ (ofRealMatrixTuple A)
      (ofRealMatrixTuple C) p * paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
        (ofRealMatrixTuple C) p) ∂μ =
      ∫ p, (star (β j p)) • (paramSepDualState α γ (ofRealMatrixTuple A) (ofRealMatrixTuple C) p *
        paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
          (ofRealMatrixTuple C) p) ∂μ :=
    integral_congr_ae <| (hSym.ae_beta_star j).mono fun _ hp ↦ by dsimp only; rw [hp]
  rw [hL, hR]; exact heq

/-- Interpolatory `A`-equation with `α i (star p)` at a conjugation-symmetric real minimizer. -/
theorem integral_star_arg_dualState_mul_target_mul_state_conjTranspose_eq_output (i : ιA) :
    ∫ p, (α i (star p)) • (paramSepDualState α γ (ofRealMatrixTuple A) (ofRealMatrixTuple C) p *
      y p * (paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) p)ᴴ) ∂μ =
      ∫ p, (α i (star p)) • (paramSepDualState α γ (ofRealMatrixTuple A) (ofRealMatrixTuple C) p *
        paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) p *
        (paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) p)ᴴ) ∂μ := by
  have heq := integral_eq_of_sub_zero
    (integrable_weighted_dualState_mul_output_mul_state_conjTranspose (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) i hAdm)
    (integrable_weighted_dualState_mul_target_mul_state_conjTranspose (ofRealMatrixTuple B)
      (ofRealMatrixTuple C) i hAdm)
    (fun _ ↦ by simp [Matrix.mul_sub, Matrix.sub_mul, smul_sub])
    (integral_gradA_eq_zero_of_isLocalMin_real_of_conjSymmetric hAdm hmin hSym i)
  have hL : ∫ p, (α i (star p)) • (paramSepDualState α γ (ofRealMatrixTuple A)
      (ofRealMatrixTuple C) p * y p *
      (paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) p)ᴴ) ∂μ =
      ∫ p, (star (α i p)) • (paramSepDualState α γ (ofRealMatrixTuple A)
        (ofRealMatrixTuple C) p * y p *
        (paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) p)ᴴ) ∂μ :=
    integral_congr_ae <| (hSym.ae_alpha_star i).mono fun _ hp ↦ by dsimp only; rw [hp]
  have hR : ∫ p, (α i (star p)) • (paramSepDualState α γ (ofRealMatrixTuple A)
      (ofRealMatrixTuple C) p * paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B)
        (ofRealMatrixTuple C) p *
      (paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) p)ᴴ) ∂μ =
      ∫ p, (star (α i p)) • (paramSepDualState α γ (ofRealMatrixTuple A) (ofRealMatrixTuple C) p *
        paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) p *
        (paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) p)ᴴ) ∂μ :=
    integral_congr_ae <| (hSym.ae_alpha_star i).mono fun _ hp ↦ by dsimp only; rw [hp]
  rw [hL, hR]; exact heq
end ConjSymmMin
end RealMin
end Optimality

/-! ### Section 9: Non-Vacuity and Sharpness Witnesses -/
section Witnesses

private theorem twoPointDirac_measurePreserving_star :
    MeasurePreserving (star : ℂ → ℂ) (Measure.dirac Complex.I + Measure.dirac (-Complex.I))
      (Measure.dirac Complex.I + Measure.dirac (-Complex.I)) := by
  refine ⟨continuous_star.measurable, ?_⟩
  rw [Measure.map_add (Measure.dirac Complex.I) (Measure.dirac (-Complex.I))
    continuous_star.measurable, Measure.map_dirac' continuous_star.measurable,
    Measure.map_dirac' continuous_star.measurable]
  have h1 : star Complex.I = -Complex.I := by simp
  have h2 : star (-Complex.I) = Complex.I := by simp
  rw [h1, h2, add_comm]

private theorem twoPointDirac_ae_iff {p : ℂ → Prop} :
    (∀ᵐ z ∂(Measure.dirac Complex.I + Measure.dirac (-Complex.I)), p z) ↔
      p Complex.I ∧ p (-Complex.I) := by simp [ae_add_measure_iff]

/-- Concrete nontrivial (`Fin 2`) witness on `μ = δ_I + δ_{-I}` satisfying `IsParamSepAdmissible`,
`IsConjSymmetricParamSep`, exact `IsLocalMin` at `y = ŷ`, and a strictly nonzero exact complex
gradient `paramSepGradC ... 0 = (4 / 5 : ℂ) • 1 ≠ 0` when `y = 0`. -/
theorem paramSep_nonvacuity_dirac_witness :
    let μ : Measure ℂ := Measure.dirac Complex.I + Measure.dirac (-Complex.I)
    let α : Fin 2 → ℂ → ℂ := fun i p ↦ if i = 0 then 2 else p
    let β : Fin 2 → ℂ → ℂ := fun _ _ ↦ 1
    let γ : Fin 2 → ℂ → ℂ := fun _ _ ↦ 1
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦ if j = 0 then 1 else 0
    let C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ if k = 0 then 1 else 0
    let yMatch : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      paramSepOutput α β γ (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C)
    IsParamSepAdmissible α β γ yMatch μ (ofRealMatrixTuple A) ∧
    IsConjSymmetricParamSep α β γ yMatch μ ∧
    IsLocalMin (fun X : (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) × (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) ×
        (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) ↦ paramSepRealSqError α β γ yMatch μ X.1 X.2.1 X.2.2)
      (A, B, C) ∧
    IsParamSepAdmissible α β γ (0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ) μ (ofRealMatrixTuple A) ∧
    IsConjSymmetricParamSep α β γ (0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ) μ ∧
    paramSepGradC α β γ (0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ) μ
      (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) 0 =
      ((4 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    ((4 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 0 := by
  intro μ α β γ A B C yMatch
  have hμ_int : ∀ {E : Type} [NormedAddCommGroup E] (f : ℂ → E), Integrable f μ := fun _ ↦
    (integrable_dirac eNorm_lt_top).add_measure (integrable_dirac eNorm_lt_top)
  have hA_eq : ∀ p : ℂ, paramSepAssemble α (ofRealMatrixTuple A) p =
      (2 + p) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun p ↦ by
    ext a b; by_cases hab : a = b <;>
      simp [α, A, Fin.sum_univ_two, paramSepAssemble_apply, hab]
  have hB_eq : ∀ p : ℂ, paramSepAssemble β (ofRealMatrixTuple B) p = 1 := fun _ ↦ by
    ext a b; by_cases hab : a = b <;>
      simp [β, B, Fin.sum_univ_two, paramSepAssemble_apply, Matrix.one_apply, hab]
  have hC_eq : ∀ p : ℂ, paramSepAssemble γ (ofRealMatrixTuple C) p = 1 := fun _ ↦ by
    ext a b; by_cases hab : a = b <;>
      simp [γ, C, Fin.sum_univ_two, paramSepAssemble_apply, Matrix.one_apply, hab]
  have hne1 : (2 : ℂ) + Complex.I ≠ 0 := fun h ↦ by have := congrArg Complex.re h; norm_num at this
  have hne2 : (2 : ℂ) + (-Complex.I) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; norm_num at this
  have hunit_at : ∀ z : ℂ, z ≠ 0 → IsUnit (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := fun z hz ↦
    (Matrix.isUnit_iff_isUnit_det _).mpr <| by simp [Fintype.card_fin, pow_two, hz]
  have hinv_at : ∀ z : ℂ, z ≠ 0 →
      (z • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = z⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun z hz ↦
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz, one_smul]
      exact Matrix.one_mul 1)
  have hAdm_of : ∀ (z : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      IsParamSepAdmissible α β γ z μ (ofRealMatrixTuple A) := fun z ↦
    ⟨(hμ_int z).aestronglyMeasurable, fun i ↦ (hμ_int (α i)).aestronglyMeasurable,
      fun j ↦ (hμ_int (β j)).aestronglyMeasurable, fun k ↦ (hμ_int (γ k)).aestronglyMeasurable,
      hμ_int _, twoPointDirac_ae_iff.mpr ⟨by rw [hA_eq]; exact hunit_at _ hne1,
        by rw [hA_eq]; exact hunit_at _ hne2⟩,
      fun i ↦ ⟨max ‖α i Complex.I • (paramSepAssemble α (ofRealMatrixTuple A) Complex.I)⁻¹‖
        ‖α i (-Complex.I) • (paramSepAssemble α (ofRealMatrixTuple A) (-Complex.I))⁻¹‖,
        twoPointDirac_ae_iff.mpr ⟨le_max_left _ _, le_max_right _ _⟩⟩, fun _ _ ↦ hμ_int _⟩
  have hα_sym : ∀ i, ∀ᵐ p ∂μ, α i (star p) = star (α i p) := fun i ↦
    Eventually.of_forall fun _ ↦ by fin_cases i <;> simp [α]
  have hβ_sym : ∀ j, ∀ᵐ p ∂μ, β j (star p) = star (β j p) := fun _ ↦
    Eventually.of_forall fun _ ↦ by simp [β]
  have hγ_sym : ∀ k, ∀ᵐ p ∂μ, γ k (star p) = star (γ k p) := fun _ ↦
    Eventually.of_forall fun _ ↦ by simp [γ]
  have hSym0 : IsConjSymmetricParamSep α β γ (0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ) μ :=
    ⟨twoPointDirac_measurePreserving_star, Eventually.of_forall fun _ ↦ by ext a b; simp,
      hα_sym, hβ_sym, hγ_sym⟩
  have hSymM : IsConjSymmetricParamSep α β γ yMatch μ :=
    ⟨twoPointDirac_measurePreserving_star,
      (ae_states_output_star A B C hSym0).mono fun _ hp ↦ hp.2.2, hα_sym, hβ_sym, hγ_sym⟩
  have hmin : IsLocalMin (fun X : (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) ×
      (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) × (Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) ↦
        paramSepRealSqError α β γ yMatch μ X.1 X.2.1 X.2.2) (A, B, C) :=
    Eventually.of_forall fun _ ↦ by
      dsimp only
      have h0 : paramSepRealSqError α β γ yMatch μ A B C = 0 := by
        simp [paramSepRealSqError_def, paramSepSqError_def, yMatch]
      rw [h0]; exact paramSepRealSqError_nonneg _ _ _ _ _ _ _ _
  have hgrad : paramSepGradC α β γ (0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ) μ
      (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) 0 =
      (4 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [paramSepGradC_def, integral_add_measure (integrable_dirac eNorm_lt_top)
      (integrable_dirac eNorm_lt_top), integral_dirac, integral_dirac]
    have hx1 : paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) Complex.I =
        (2 + Complex.I)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [paramSepState_def, hA_eq, hB_eq, hinv_at _ hne1, Matrix.mul_one]
    have hx2 : paramSepState α β (ofRealMatrixTuple A) (ofRealMatrixTuple B) (-Complex.I) =
        (2 - Complex.I)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [paramSepState_def, hA_eq, hB_eq, hinv_at _ hne2, Matrix.mul_one, sub_eq_add_neg]
    simp only [paramSepOutput_def, hC_eq, Matrix.one_mul, hx1, hx2, γ, star_one,
      Pi.zero_apply, sub_zero, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← add_smul, smul_smul]
    congr 1
    have hc1 : star (2 + Complex.I)⁻¹ = (2 - Complex.I)⁻¹ := by
      rw [Complex.star_def, map_inv₀, map_add, map_ofNat, Complex.conj_I, ← sub_eq_add_neg]
    have hc2 : star (2 - Complex.I)⁻¹ = (2 + Complex.I)⁻¹ := by
      rw [Complex.star_def, map_inv₀, map_sub, map_ofNat, Complex.conj_I, sub_neg_eq_add]
    have hinv : (2 + Complex.I)⁻¹ * (2 - Complex.I)⁻¹ = (5 : ℂ)⁻¹ := by
      rw [← mul_inv, show (2 + Complex.I) * (2 - Complex.I) = (5 : ℂ) from by
        ring_nf; rw [Complex.I_sq]; norm_num]
    rw [hc1, hc2, hinv, mul_comm (2 - Complex.I)⁻¹, hinv]; ring
  exact ⟨hAdm_of yMatch, hSymM, hmin, hAdm_of 0, hSym0, hgrad,
    fun h ↦ by have := congrFun (congrFun h 0) 0; simp at this⟩

/-- Sharpness witness: `A = 0` violates `IsParamSepAdmissible` on `μ = δ_I + δ_{-I}` because
`paramSepAssemble α 0 p = 0` is singular on a set of positive measure. -/
theorem paramSep_not_admissible_zero_witness :
    let μ : Measure ℂ := Measure.dirac Complex.I + Measure.dirac (-Complex.I)
    let α : Fin 2 → ℂ → ℂ := fun i p ↦ if i = 0 then 2 else p
    let β : Fin 2 → ℂ → ℂ := fun _ _ ↦ 1
    let γ : Fin 2 → ℂ → ℂ := fun _ _ ↦ 1
    ¬ IsParamSepAdmissible α β γ (0 : ℂ → Matrix (Fin 2) (Fin 2) ℂ) μ
      (0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) := by
  intro μ α β γ hAdm
  have h := (twoPointDirac_ae_iff.mp hAdm.ae_isUnit).1
  rw [paramSepAssemble_zero] at h; exact not_isUnit_zero h

end Witnesses
end Matrix
