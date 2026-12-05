module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Riesz Bilinear Operators and Hilbert–Schmidt Bilinear Traces

Develops the canonical Riesz linear isometric equivalence `InnerProductSpace.bilinToOperator`
between bounded real bilinear forms `H →L[ℝ] H →L[ℝ] ℝ` and bounded linear endomorphisms
`H →L[ℝ] H` on a complete real Hilbert space `H`, the Fréchet gradient vector `ContDiff.gradVec`
and Fréchet Hessian operator `ContDiff.hessianOp`, Hilbert-basis bilinear and quadratic trace
pairings `ContinuousLinearMap.bilinearTrace` and `ContinuousLinearMap.quadraticTrace` along
Hilbert–Schmidt operators, exact bridges to `ContinuousLinearMap.hilbertSchmidtInner` and
`ContinuousLinearMap.operatorTrace`, Meise–Vogt bimodule factorization and symmetric difference
estimates, and concrete witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `InnerProductSpace.bilinToOperator`, `InnerProductSpace.inner_bilinToOperator_left`,
  `InnerProductSpace.inner_bilinToOperator_right`, `InnerProductSpace.bilinToOperator_symm_apply`,
  `InnerProductSpace.norm_bilinToOperator`, `InnerProductSpace.adjoint_bilinToOperator`,
  `InnerProductSpace.isSelfAdjoint_bilinToOperator_iff`: Riesz linear isometric equivalence
  between bounded bilinear forms and bounded operators, with inner-product, norm, adjoint, and
  symmetry characterizations.
- `ContDiff.gradVec`, `ContDiff.hessianOp`, `ContDiff.inner_gradVec_left`,
  `ContDiff.inner_hessianOp_left`, `ContDiff.norm_gradVec`, `ContDiff.norm_hessianOp`,
  `ContDiffAt.isSelfAdjoint_hessianOp`, `ContDiff.gradVec_half_inner_self_of_isSelfAdjoint`,
  `ContDiff.hessianOp_half_inner_self_of_isSelfAdjoint`: Fréchet gradient vector and Hessian
  operator, norm equalities, linearity, self-adjointness at `C²` points, and quadratic evaluation.
- `ContinuousLinearMap.bilinearTrace`, `ContinuousLinearMap.quadraticTrace`,
  `ContinuousLinearMap.bilinearTrace_eq_quadraticTrace`,
  `ContinuousLinearMap.quadraticTrace_eq_hilbertSchmidtInner`,
  `ContinuousLinearMap.quadraticTrace_eq_of_hilbertBasis`,
  `ContinuousLinearMap.bilinearTrace_eq_of_hilbertBasis`,
  `ContinuousLinearMap.IsHilbertSchmidt.adjoint_comp_comp_mem_traceClass`,
  `ContinuousLinearMap.quadraticTrace_eq_operatorTrace`,
  `ContinuousLinearMap.quadraticTrace_self_eq_operatorTrace`,
  `ContinuousLinearMap.abs_quadraticTrace_le`, `ContinuousLinearMap.abs_bilinearTrace_le`:
  Hilbert-basis trace pairings, basis independence, trace-class bridge, and Cauchy–Schwarz bounds.
- `ContinuousLinearMap.quadraticTrace_adjoint_comp_left`,
  `ContinuousLinearMap.quadraticTrace_comp_right`, `ContinuousLinearMap.abs_quadraticTrace_comp_le`,
  `ContinuousLinearMap.quadraticTrace_self_sub_self`,
  `ContinuousLinearMap.bilinearTrace_self_sub_self`,
  `ContinuousLinearMap.abs_quadraticTrace_self_sub_self_le`,
  `ContinuousLinearMap.quadraticTrace_self_sub_self_eq_adjoint_comp_right`,
  `ContinuousLinearMap.quadraticTrace_self_sub_self_eq_comp_left`,
  `ContinuousLinearMap.quadraticTrace_self_sub_self_of_sub_eq_comp`,
  `ContinuousLinearMap.abs_quadraticTrace_self_sub_self_le_of_sub_eq_comp`: Meise–Vogt bimodule
  operator shifts, factorized Hilbert–Schmidt bounds, and symmetric trace difference estimates.
- `ContDiff.hessianOp_half_inner_self_euclid_two`,
  `ContinuousLinearMap.quadraticTrace_diag_euclid_two`,
  `InnerProductSpace.exists_not_isSelfAdjoint_bilinToOperator_fin_two`: concrete witnesses on
  `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace ENNReal

/-! ### 1. Riesz Bilinear-Form–Operator Isometric Equivalence -/

namespace InnerProductSpace

section BilinToOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Riesz representation of bounded real bilinear forms as bounded operators.**
On a complete real Hilbert space `H`, post-composing `B : H →L[ℝ] H →L[ℝ] ℝ` with
`(toDual ℝ H).symm` defines a linear isometric equivalence `(H →L[ℝ] H →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (H →L[ℝ] H)`
characterized uniquely by `⟪bilinToOperator B u, v⟫_ℝ = B u v` for all `u, v : H`. -/
def bilinToOperator : (H →L[ℝ] H →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (H →L[ℝ] H) where
  toFun B := (toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap.comp B
  invFun T := (toDual ℝ H).toLinearIsometry.toContinuousLinearMap.comp T
  map_add' B₁ B₂ := by ext u; simp
  map_smul' c B := by ext u; simp
  left_inv B := by ext u v; simp
  right_inv T := by ext u; exact ext_inner_right ℝ fun _ ↦ toDual_symm_apply
  norm_map' B := by
    let Φ := (toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun u ↦ ?_
      change ‖(toDual ℝ H).symm (B u)‖ ≤ ‖B‖ * ‖u‖
      rw [LinearIsometryEquiv.norm_map]
      exact B.le_opNorm u
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (Φ.comp B)) fun u ↦ ?_
      rw [← (toDual ℝ H).symm.norm_map (B u)]
      exact (Φ.comp B).le_opNorm u

/-- Definitional formula for `InnerProductSpace.bilinToOperator` on a bilinear form `B`. -/
theorem bilinToOperator_def (B : H →L[ℝ] H →L[ℝ] ℝ) :
    bilinToOperator B = (toDual ℝ H).symm.toLinearIsometry.toContinuousLinearMap.comp B :=
  rfl

/-- Definitional formula for `InnerProductSpace.bilinToOperator.symm` on an operator `T`. -/
theorem bilinToOperator_symm_def (T : H →L[ℝ] H) :
    bilinToOperator.symm T = (toDual ℝ H).toLinearIsometry.toContinuousLinearMap.comp T :=
  rfl

/-- Pointwise evaluation of `InnerProductSpace.bilinToOperator` via `(toDual ℝ H).symm`. -/
theorem bilinToOperator_apply (B : H →L[ℝ] H →L[ℝ] ℝ) (u : H) :
    bilinToOperator B u = (toDual ℝ H).symm (B u) :=
  rfl

@[simp, grind =]
theorem inner_bilinToOperator_left (B : H →L[ℝ] H →L[ℝ] ℝ) (u v : H) :
    ⟪bilinToOperator B u, v⟫_ℝ = B u v :=
  toDual_symm_apply

@[simp, grind =]
theorem inner_bilinToOperator_right (B : H →L[ℝ] H →L[ℝ] ℝ) (u v : H) :
    ⟪u, bilinToOperator B v⟫_ℝ = B v u := by
  rw [real_inner_comm, inner_bilinToOperator_left]

@[simp, grind =]
theorem bilinToOperator_symm_apply (T : H →L[ℝ] H) (u v : H) :
    bilinToOperator.symm T u v = ⟪T u, v⟫_ℝ :=
  rfl

/-- `InnerProductSpace.bilinToOperator` agrees with `InnerProductSpace.continuousLinearMapOfBilin`
over `ℝ`. -/
theorem bilinToOperator_eq_continuousLinearMapOfBilin (B : H →L[ℝ] H →L[ℝ] ℝ) :
    bilinToOperator B = continuousLinearMapOfBilin B :=
  rfl

/-- Uniqueness characterization of `bilinToOperator`: `T = bilinToOperator B` if and only if
`⟪T u, v⟫_ℝ = B u v` for all `u, v : H`. -/
theorem eq_bilinToOperator_iff {T : H →L[ℝ] H} {B : H →L[ℝ] H →L[ℝ] ℝ} :
    T = bilinToOperator B ↔ ∀ u v : H, ⟪T u, v⟫_ℝ = B u v := by
  refine ⟨fun h u v ↦ h ▸ inner_bilinToOperator_left B u v, fun h ↦ ?_⟩
  ext u
  exact ext_inner_right ℝ fun v ↦ (h u v).trans (inner_bilinToOperator_left B u v).symm

/-- `InnerProductSpace.bilinToOperator` preserves the operator norm: `‖bilinToOperator B‖ = ‖B‖`. -/
theorem norm_bilinToOperator (B : H →L[ℝ] H →L[ℝ] ℝ) :
    ‖bilinToOperator B‖ = ‖B‖ :=
  bilinToOperator.norm_map B

/-- Taking the Hilbert-space adjoint corresponds under `InnerProductSpace.bilinToOperator` to
flipping the arguments of the bilinear form. -/
@[simp, grind =]
theorem adjoint_bilinToOperator (B : H →L[ℝ] H →L[ℝ] ℝ) :
    ContinuousLinearMap.adjoint (bilinToOperator B) = bilinToOperator B.flip := by
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_bilinToOperator_right,
    inner_bilinToOperator_left, ContinuousLinearMap.flip_apply]

/-- The operator `bilinToOperator B` is self-adjoint if and only if `B` is symmetric. -/
@[simp, grind =]
theorem isSelfAdjoint_bilinToOperator_iff (B : H →L[ℝ] H →L[ℝ] ℝ) :
    IsSelfAdjoint (bilinToOperator B) ↔ ∀ u v : H, B u v = B v u := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_bilinToOperator,
    bilinToOperator.injective.eq_iff]
  refine ⟨fun h u v ↦ (DFunLike.congr_fun (DFunLike.congr_fun h u) v).symm, fun h ↦ ?_⟩
  ext u v; exact (h u v).symm

end BilinToOperator

end InnerProductSpace

/-! ### 2. Fréchet Gradient Vector and Fréchet Hessian Operator -/

namespace ContDiff

section GradHessian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Fréchet gradient vector of a real functional on a Hilbert space.**
`ContDiff.gradVec φ x` is the Riesz vector representative of `fderiv ℝ φ x` in `H` (defaulting to
`0` where `φ` is not differentiable, matching `fderiv`). -/
def gradVec (φ : H → ℝ) (x : H) : H :=
  (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ φ x)

/-- Definitional formula for `ContDiff.gradVec`. -/
theorem gradVec_def (φ : H → ℝ) (x : H) :
    gradVec φ x = (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ φ x) :=
  rfl

/-- **Fréchet Hessian operator of a real functional on a Hilbert space.**
`ContDiff.hessianOp φ x` is the bounded linear endomorphism `H →L[ℝ] H` representing
`fderiv ℝ (fderiv ℝ φ) x` via `InnerProductSpace.bilinToOperator`. -/
def hessianOp (φ : H → ℝ) (x : H) : H →L[ℝ] H :=
  InnerProductSpace.bilinToOperator (fderiv ℝ (fderiv ℝ φ) x)

/-- Definitional formula for `ContDiff.hessianOp`. -/
theorem hessianOp_def (φ : H → ℝ) (x : H) :
    hessianOp φ x = InnerProductSpace.bilinToOperator (fderiv ℝ (fderiv ℝ φ) x) :=
  rfl

/-- Pointwise evaluation of `ContDiff.hessianOp` via `(InnerProductSpace.toDual ℝ H).symm`. -/
theorem hessianOp_apply (φ : H → ℝ) (x u : H) :
    hessianOp φ x u = (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ (fderiv ℝ φ) x u) :=
  rfl

@[simp, grind =]
theorem inner_gradVec_left (φ : H → ℝ) (x u : H) :
    ⟪gradVec φ x, u⟫_ℝ = fderiv ℝ φ x u :=
  InnerProductSpace.toDual_symm_apply

@[simp, grind =]
theorem inner_gradVec_right (φ : H → ℝ) (x u : H) :
    ⟪u, gradVec φ x⟫_ℝ = fderiv ℝ φ x u := by
  rw [real_inner_comm, inner_gradVec_left]

@[simp, grind =]
theorem toDual_gradVec (φ : H → ℝ) (x : H) :
    InnerProductSpace.toDual ℝ H (gradVec φ x) = fderiv ℝ φ x :=
  (InnerProductSpace.toDual ℝ H).apply_symm_apply _

@[simp, grind =]
theorem inner_hessianOp_left (φ : H → ℝ) (x u v : H) :
    ⟪hessianOp φ x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ φ) x u v :=
  InnerProductSpace.inner_bilinToOperator_left _ u v

@[simp, grind =]
theorem inner_hessianOp_right (φ : H → ℝ) (x u v : H) :
    ⟪u, hessianOp φ x v⟫_ℝ = fderiv ℝ (fderiv ℝ φ) x v u :=
  InnerProductSpace.inner_bilinToOperator_right _ u v

@[simp, grind =]
theorem bilinToOperator_symm_hessianOp (φ : H → ℝ) (x : H) :
    InnerProductSpace.bilinToOperator.symm (hessianOp φ x) = fderiv ℝ (fderiv ℝ φ) x :=
  InnerProductSpace.bilinToOperator.symm_apply_apply _

/-- Norm equality for the Fréchet gradient vector: `‖gradVec φ x‖ = ‖fderiv ℝ φ x‖`. -/
@[simp, grind =]
theorem norm_gradVec (φ : H → ℝ) (x : H) :
    ‖gradVec φ x‖ = ‖fderiv ℝ φ x‖ :=
  (InnerProductSpace.toDual ℝ H).symm.norm_map _

/-- Operator-norm equality for the Fréchet Hessian operator:
`‖hessianOp φ x‖ = ‖fderiv ℝ (fderiv ℝ φ) x‖`. -/
@[simp, grind =]
theorem norm_hessianOp (φ : H → ℝ) (x : H) :
    ‖hessianOp φ x‖ = ‖fderiv ℝ (fderiv ℝ φ) x‖ :=
  InnerProductSpace.norm_bilinToOperator _

/-- The Fréchet derivative of `gradVec φ` equals `hessianOp φ` at every point. -/
theorem fderiv_gradVec (φ : H → ℝ) (x : H) :
    fderiv ℝ (gradVec φ) x = hessianOp φ x :=
  (InnerProductSpace.toDual ℝ H).symm.toContinuousLinearEquiv.comp_fderiv

@[simp] theorem gradVec_zero (x : H) : gradVec (0 : H → ℝ) x = 0 := by simp [gradVec_def]

@[simp] theorem gradVec_const (c : ℝ) (x : H) : gradVec (fun _ : H ↦ c) x = 0 := by
  simp [gradVec_def]

/-- Scalar-multiple linearity of `ContDiff.gradVec` in `φ`. -/
@[simp]
theorem gradVec_const_smul (c : ℝ) (φ : H → ℝ) (x : H) :
    gradVec (c • φ) x = c • gradVec φ x := by
  rw [gradVec_def, gradVec_def, fderiv_const_smul_field, Pi.smul_apply, map_smul]

@[simp]
theorem gradVec_neg (φ : H → ℝ) (x : H) : gradVec (-φ) x = -gradVec φ x := by
  simpa using gradVec_const_smul (-1 : ℝ) φ x

/-- Additivity of `ContDiff.gradVec` at a point of differentiability. -/
theorem gradVec_add {φ ψ : H → ℝ} {x : H}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    gradVec (φ + ψ) x = gradVec φ x + gradVec ψ x := by
  rw [gradVec_def, gradVec_def, gradVec_def, fderiv_add hφ hψ, map_add]

/-- Subtraction of `ContDiff.gradVec` at a point of differentiability. -/
theorem gradVec_sub {φ ψ : H → ℝ} {x : H}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    gradVec (φ - ψ) x = gradVec φ x - gradVec ψ x := by
  rw [gradVec_def, gradVec_def, gradVec_def, fderiv_sub hφ hψ, map_sub]

@[simp] theorem hessianOp_zero (x : H) : hessianOp (0 : H → ℝ) x = 0 := by simp [hessianOp_def]

@[simp]
theorem hessianOp_const (c : ℝ) (x : H) : hessianOp (fun _ : H ↦ c) x = 0 := by
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  have hf : fderiv ℝ (fun _ : H ↦ c) = 0 := funext fun _ ↦ fderiv_const_apply c
  simp [hf]

/-- Scalar-multiple linearity of `ContDiff.hessianOp` in `φ`. -/
@[simp]
theorem hessianOp_const_smul (c : ℝ) (φ : H → ℝ) (x : H) :
    hessianOp (c • φ) x = c • hessianOp φ x := by
  rw [hessianOp_def, hessianOp_def, fderiv_const_smul_field,
    fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ φ), Pi.smul_apply, map_smul]

@[simp]
theorem hessianOp_neg (φ : H → ℝ) (x : H) : hessianOp (-φ) x = -hessianOp φ x := by
  simpa using hessianOp_const_smul (-1 : ℝ) φ x

/-- Additivity of `ContDiff.hessianOp` for `C²` functionals at `x`. -/
theorem hessianOp_add {φ ψ : H → ℝ} {x : H}
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ x) :
    hessianOp (φ + ψ) x = hessianOp φ x + hessianOp ψ x := by
  have hev : fderiv ℝ (φ + ψ) =ᶠ[𝓝 x] fderiv ℝ φ + fderiv ℝ ψ := by
    filter_upwards [(hφ.of_le (m := 1) (by norm_num)).eventually (by simp),
      (hψ.of_le (m := 1) (by norm_num)).eventually (by simp)] with y hφy hψy
    exact fderiv_add (hφy.differentiableAt one_ne_zero) (hψy.differentiableAt one_ne_zero)
  have hdφ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdψ : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [hessianOp_def, hessianOp_def, hessianOp_def, hev.fderiv_eq, fderiv_add hdφ hdψ, map_add]

/-- Subtraction of `ContDiff.hessianOp` for `C²` functionals at `x`. -/
theorem hessianOp_sub {φ ψ : H → ℝ} {x : H}
    (hφ : ContDiffAt ℝ 2 φ x) (hψ : ContDiffAt ℝ 2 ψ x) :
    hessianOp (φ - ψ) x = hessianOp φ x - hessianOp ψ x := by
  have hψ_neg : ContDiffAt ℝ 2 (-ψ) x := hψ.neg
  rw [sub_eq_add_neg, hessianOp_add hφ hψ_neg, hessianOp_neg, sub_eq_add_neg]

private theorem fderiv_half_inner_self_of_isSelfAdjoint {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (x : H) :
    fderiv ℝ (fun y : H ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ) x =
      InnerProductSpace.toDual ℝ H (A x) := by
  have hinner : HasFDerivAt (fun y : H ↦ ⟪A y, y⟫_ℝ)
      ((fderivInnerCLM ℝ (A x, x)).comp (A.prod (ContinuousLinearMap.id ℝ H))) x :=
    A.hasFDerivAt.inner ℝ (hasFDerivAt_id x)
  rw [(hinner.const_mul (1 / 2 : ℝ)).fderiv]
  ext u
  have hsymm : ⟪A u, x⟫_ℝ = ⟪A x, u⟫_ℝ := by
    rw [← A.adjoint_inner_right u x, ContinuousLinearMap.isSelfAdjoint_iff'.mp hA,
      real_inner_comm]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul]
  linarith [hsymm]

/-- For a self-adjoint bounded operator `A : H →L[ℝ] H`, the Fréchet gradient vector of
`x ↦ (1 / 2) * ⟪A x, x⟫_ℝ` at `x` equals `A x`. -/
theorem gradVec_half_inner_self_of_isSelfAdjoint {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (x : H) :
    gradVec (fun y : H ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ) x = A x := by
  rw [gradVec_def, fderiv_half_inner_self_of_isSelfAdjoint hA x,
    (InnerProductSpace.toDual ℝ H).symm_apply_apply]

/-- For a self-adjoint bounded operator `A : H →L[ℝ] H`, the Fréchet Hessian operator of
`x ↦ (1 / 2) * ⟪A x, x⟫_ℝ` at every `x : H` equals `A`. -/
theorem hessianOp_half_inner_self_of_isSelfAdjoint {A : H →L[ℝ] H}
    (hA : IsSelfAdjoint A) (x : H) :
    hessianOp (fun y : H ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ) x = A := by
  rw [← fderiv_gradVec, funext (gradVec_half_inner_self_of_isSelfAdjoint hA), A.fderiv]

end GradHessian

end ContDiff

namespace ContDiffAt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Symmetry / self-adjointness of the Fréchet Hessian operator.**
If `φ : H → ℝ` is `C²` at `x`, then `ContDiff.hessianOp φ x` is self-adjoint on `H`. -/
theorem isSelfAdjoint_hessianOp {φ : H → ℝ} {x : H} (hφ : ContDiffAt ℝ 2 φ x) :
    IsSelfAdjoint (ContDiff.hessianOp φ x) := by
  rw [ContDiff.hessianOp_def, InnerProductSpace.isSelfAdjoint_bilinToOperator_iff]
  exact fun u v ↦ hφ.isSymmSndFDerivAt (by norm_num) u v

end ContDiffAt

/-! ### 3. Hilbert-Basis Bilinear Trace Pairing and Meise–Vogt Factorization Bounds -/

namespace ContinuousLinearMap

section BilinearTraceDefs

variable {ι U H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Hilbert-basis bilinear trace pairing.**
For `b : HilbertBasis ι ℝ U`, `B : H →L[ℝ] H →L[ℝ] ℝ`, and `R₁ R₂ : U →L[ℝ] H`,
`B.bilinearTrace b R₁ R₂` is `∑' i : ι, B (R₁ (b i)) (R₂ (b i))`. -/
def bilinearTrace (B : H →L[ℝ] H →L[ℝ] ℝ) (b : HilbertBasis ι ℝ U)
    (R₁ R₂ : U →L[ℝ] H) : ℝ :=
  ∑' i : ι, B (R₁ (b i)) (R₂ (b i))

/-- Definitional formula for `ContinuousLinearMap.bilinearTrace`. -/
theorem bilinearTrace_def (B : H →L[ℝ] H →L[ℝ] ℝ) (b : HilbertBasis ι ℝ U)
    (R₁ R₂ : U →L[ℝ] H) :
    B.bilinearTrace b R₁ R₂ = ∑' i : ι, B (R₁ (b i)) (R₂ (b i)) :=
  rfl

/-- **Hilbert-basis quadratic operator trace pairing.**
For `b : HilbertBasis ι ℝ U`, `T : H →L[ℝ] H`, and `R₁ R₂ : U →L[ℝ] H`,
`T.quadraticTrace b R₁ R₂` is `∑' i : ι, ⟪T (R₁ (b i)), R₂ (b i)⟫_ℝ`. -/
def quadraticTrace (T : H →L[ℝ] H) (b : HilbertBasis ι ℝ U)
    (R₁ R₂ : U →L[ℝ] H) : ℝ :=
  ∑' i : ι, ⟪T (R₁ (b i)), R₂ (b i)⟫_ℝ

/-- Definitional formula for `ContinuousLinearMap.quadraticTrace`. -/
theorem quadraticTrace_def (T : H →L[ℝ] H) (b : HilbertBasis ι ℝ U)
    (R₁ R₂ : U →L[ℝ] H) :
    T.quadraticTrace b R₁ R₂ = ∑' i : ι, ⟪T (R₁ (b i)), R₂ (b i)⟫_ℝ :=
  rfl

@[simp]
theorem bilinearTrace_zero_form (b : HilbertBasis ι ℝ U) (R₁ R₂ : U →L[ℝ] H) :
    (0 : H →L[ℝ] H →L[ℝ] ℝ).bilinearTrace b R₁ R₂ = 0 := by
  simp [bilinearTrace_def]

@[simp]
theorem bilinearTrace_zero_left (B : H →L[ℝ] H →L[ℝ] ℝ) (b : HilbertBasis ι ℝ U)
    (R₂ : U →L[ℝ] H) : B.bilinearTrace b 0 R₂ = 0 := by
  simp [bilinearTrace_def]

@[simp]
theorem bilinearTrace_zero_right (B : H →L[ℝ] H →L[ℝ] ℝ) (b : HilbertBasis ι ℝ U)
    (R₁ : U →L[ℝ] H) : B.bilinearTrace b R₁ 0 = 0 := by
  simp [bilinearTrace_def]

@[simp]
theorem quadraticTrace_zero_op (b : HilbertBasis ι ℝ U) (R₁ R₂ : U →L[ℝ] H) :
    (0 : H →L[ℝ] H).quadraticTrace b R₁ R₂ = 0 := by
  simp [quadraticTrace_def]

@[simp]
theorem quadraticTrace_zero_left (T : H →L[ℝ] H) (b : HilbertBasis ι ℝ U)
    (R₂ : U →L[ℝ] H) : T.quadraticTrace b 0 R₂ = 0 := by
  simp [quadraticTrace_def]

@[simp]
theorem quadraticTrace_zero_right (T : H →L[ℝ] H) (b : HilbertBasis ι ℝ U)
    (R₁ : U →L[ℝ] H) : T.quadraticTrace b R₁ 0 = 0 := by
  simp [quadraticTrace_def]

/-- **Meise–Vogt right-composition operator shift.**
For any bounded endomorphisms `S, T : H →L[ℝ] H` and `R₁ R₂ : U →L[ℝ] H`,
`(T.comp S).quadraticTrace b R₁ R₂ = T.quadraticTrace b (S.comp R₁) R₂`. -/
theorem quadraticTrace_comp_right (T S : H →L[ℝ] H) (b : HilbertBasis ι ℝ U)
    (R₁ R₂ : U →L[ℝ] H) :
    (T.comp S).quadraticTrace b R₁ R₂ = T.quadraticTrace b (S.comp R₁) R₂ :=
  rfl

end BilinearTraceDefs

section BilinearTraceCompleteTarget

variable {ι U H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Riesz equivalence between bilinear and quadratic trace pairings.**
For every `B : H →L[ℝ] H →L[ℝ] ℝ`, Hilbert basis `b`, and `R₁ R₂ : U →L[ℝ] H`,
`B.bilinearTrace b R₁ R₂ = (InnerProductSpace.bilinToOperator B).quadraticTrace b R₁ R₂`. -/
@[simp, grind =]
theorem bilinearTrace_eq_quadraticTrace (B : H →L[ℝ] H →L[ℝ] ℝ)
    (b : HilbertBasis ι ℝ U) (R₁ R₂ : U →L[ℝ] H) :
    B.bilinearTrace b R₁ R₂ =
      (InnerProductSpace.bilinToOperator B).quadraticTrace b R₁ R₂ := by
  simp only [bilinearTrace_def, quadraticTrace_def, InnerProductSpace.inner_bilinToOperator_left]

/-- Inverse Riesz bridge: `T.quadraticTrace b R₁ R₂` equals the bilinear trace of
`InnerProductSpace.bilinToOperator.symm T`. -/
theorem bilinearTrace_symm_eq_quadraticTrace (T : H →L[ℝ] H) (b : HilbertBasis ι ℝ U)
    (R₁ R₂ : U →L[ℝ] H) :
    (InnerProductSpace.bilinToOperator.symm T).bilinearTrace b R₁ R₂ =
      T.quadraticTrace b R₁ R₂ := by
  rw [bilinearTrace_eq_quadraticTrace, LinearIsometryEquiv.apply_symm_apply]

/-- **Meise–Vogt left-adjoint operator shift.**
For any bounded endomorphisms `S, T : H →L[ℝ] H` and `R₁ R₂ : U →L[ℝ] H`,
`(S.adjoint.comp T).quadraticTrace b R₁ R₂ = T.quadraticTrace b R₁ (S.comp R₂)`. -/
theorem quadraticTrace_adjoint_comp_left (S T : H →L[ℝ] H) (b : HilbertBasis ι ℝ U)
    (R₁ R₂ : U →L[ℝ] H) :
    (S.adjoint.comp T).quadraticTrace b R₁ R₂ = T.quadraticTrace b R₁ (S.comp R₂) := by
  simp only [quadraticTrace_def, comp_apply, adjoint_inner_left]

/-- Adjoint conjugation of `quadraticTrace`: for any `S : H →L[ℝ] H`,
`S.adjoint.quadraticTrace b R₁ R₂ = S.quadraticTrace b R₂ R₁`. -/
@[simp]
theorem quadraticTrace_adjoint (S : H →L[ℝ] H) (b : HilbertBasis ι ℝ U)
    (R₁ R₂ : U →L[ℝ] H) :
    S.adjoint.quadraticTrace b R₁ R₂ = S.quadraticTrace b R₂ R₁ := by
  rw [quadraticTrace_def, quadraticTrace_def]
  refine tsum_congr fun i ↦ ?_
  rw [adjoint_inner_left, real_inner_comm]

/-- Symmetry of `quadraticTrace` in `(R₁, R₂)` when `T` is self-adjoint. -/
theorem quadraticTrace_comm_of_isSelfAdjoint {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (b : HilbertBasis ι ℝ U) (R₁ R₂ : U →L[ℝ] H) :
    T.quadraticTrace b R₁ R₂ = T.quadraticTrace b R₂ R₁ := by
  simpa only [ContinuousLinearMap.isSelfAdjoint_iff'.mp hT] using
    quadraticTrace_adjoint T b R₁ R₂

end BilinearTraceCompleteTarget

section BilinearTraceHilbertSchmidt

variable {ι ι₁ ι₂ U H K W : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

omit [CompleteSpace H] in
/-- **Absolute summability of the quadratic trace series.**
When `R₁, R₂ : U →L[ℝ] H` are Hilbert–Schmidt, `i ↦ |⟪T (R₁ (b i)), R₂ (b i)⟫_ℝ|` is summable in
every Hilbert basis `b` of `U`. -/
theorem IsHilbertSchmidt.summable_abs_quadraticTrace {R₁ R₂ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (b : HilbertBasis ι ℝ U) (T : H →L[ℝ] H) :
    Summable fun i : ι ↦ |⟪T (R₁ (b i)), R₂ (b i)⟫_ℝ| := by
  simpa only [Real.norm_eq_abs, comp_apply] using
    (hR₁.comp_left T).summable_norm_inner_apply hR₂ b

omit [CompleteSpace H] in
/-- Unconditional summability of `i ↦ ⟪T (R₁ (b i)), R₂ (b i)⟫_ℝ` for Hilbert–Schmidt `R₁, R₂`. -/
theorem IsHilbertSchmidt.summable_quadraticTrace {R₁ R₂ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (b : HilbertBasis ι ℝ U) (T : H →L[ℝ] H) :
    Summable fun i : ι ↦ ⟪T (R₁ (b i)), R₂ (b i)⟫_ℝ :=
  .of_abs (hR₁.summable_abs_quadraticTrace hR₂ b T)

/-- **Absolute summability of the bilinear trace series.**
When `R₁, R₂ : U →L[ℝ] H` are Hilbert–Schmidt, `i ↦ |B (R₁ (b i)) (R₂ (b i))|` is summable in
every Hilbert basis `b` of `U`. -/
theorem IsHilbertSchmidt.summable_abs_bilinearTrace {R₁ R₂ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (b : HilbertBasis ι ℝ U) (B : H →L[ℝ] H →L[ℝ] ℝ) :
    Summable fun i : ι ↦ |B (R₁ (b i)) (R₂ (b i))| := by
  simpa only [InnerProductSpace.inner_bilinToOperator_left] using
    hR₁.summable_abs_quadraticTrace hR₂ b (InnerProductSpace.bilinToOperator B)

/-- Unconditional summability of `i ↦ B (R₁ (b i)) (R₂ (b i))` for Hilbert–Schmidt `R₁, R₂`. -/
theorem IsHilbertSchmidt.summable_bilinearTrace {R₁ R₂ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (b : HilbertBasis ι ℝ U) (B : H →L[ℝ] H →L[ℝ] ℝ) :
    Summable fun i : ι ↦ B (R₁ (b i)) (R₂ (b i)) :=
  .of_abs (hR₁.summable_abs_bilinearTrace hR₂ b B)

omit [CompleteSpace H] in
/-- **Exact bridge from `quadraticTrace` to `hilbertSchmidtInner`.**
For Hilbert–Schmidt `R₁, R₂ : U →L[ℝ] H` and any Hilbert basis `b` of `U`,
`T.quadraticTrace b R₁ R₂ = (T.comp R₁).hilbertSchmidtInner R₂`. -/
theorem quadraticTrace_eq_hilbertSchmidtInner {R₁ R₂ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (b : HilbertBasis ι ℝ U) (T : H →L[ℝ] H) :
    T.quadraticTrace b R₁ R₂ = (T.comp R₁).hilbertSchmidtInner R₂ := by
  rw [quadraticTrace_def, hilbertSchmidtInner_eq_tsum (hR₁.comp_left T) hR₂ b]
  rfl

omit [CompleteSpace H] in
/-- **Basis independence of `quadraticTrace`.**
For Hilbert–Schmidt `R₁, R₂ : U →L[ℝ] H`, `T.quadraticTrace b₁ R₁ R₂ = T.quadraticTrace b₂ R₁ R₂`
across arbitrary `b₁ : HilbertBasis ι₁ ℝ U` and `b₂ : HilbertBasis ι₂ ℝ U`. -/
theorem quadraticTrace_eq_of_hilbertBasis {R₁ R₂ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (b₁ : HilbertBasis ι₁ ℝ U) (b₂ : HilbertBasis ι₂ ℝ U) (T : H →L[ℝ] H) :
    T.quadraticTrace b₁ R₁ R₂ = T.quadraticTrace b₂ R₁ R₂ := by
  rw [quadraticTrace_eq_hilbertSchmidtInner hR₁ hR₂ b₁ T,
    quadraticTrace_eq_hilbertSchmidtInner hR₁ hR₂ b₂ T]

/-- **Basis independence of `bilinearTrace`.**
For Hilbert–Schmidt `R₁, R₂ : U →L[ℝ] H`, `B.bilinearTrace b₁ R₁ R₂ = B.bilinearTrace b₂ R₁ R₂`
across arbitrary `b₁ : HilbertBasis ι₁ ℝ U` and `b₂ : HilbertBasis ι₂ ℝ U`. -/
theorem bilinearTrace_eq_of_hilbertBasis {R₁ R₂ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (b₁ : HilbertBasis ι₁ ℝ U) (b₂ : HilbertBasis ι₂ ℝ U)
    (B : H →L[ℝ] H →L[ℝ] ℝ) :
    B.bilinearTrace b₁ R₁ R₂ = B.bilinearTrace b₂ R₁ R₂ := by
  rw [bilinearTrace_eq_quadraticTrace, bilinearTrace_eq_quadraticTrace,
    quadraticTrace_eq_of_hilbertBasis hR₁ hR₂ b₁ b₂]

/-- **Trace-class membership of `R₂† ∘L (T ∘L R₁)`.**
When `R₁, R₂ : U →L[ℝ] H` are Hilbert–Schmidt and `T : H →L[ℝ] H` is bounded,
`R₂.adjoint.comp (T.comp R₁)` belongs to the trace-class ideal on `U`. -/
theorem IsHilbertSchmidt.adjoint_comp_comp_mem_traceClass {R₁ R₂ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt) (T : H →L[ℝ] H) :
    R₂.adjoint.comp (T.comp R₁) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge U U).finiteSubmodule :=
  hR₂.adjoint.comp_mem_traceClass (hR₁.comp_left T)

/-- **Exact bridge from `quadraticTrace` to `operatorTrace`.**
For Hilbert–Schmidt `R₁, R₂ : U →L[ℝ] H`, bounded `T : H →L[ℝ] H`, and any Hilbert basis `b` of `U`,
`T.quadraticTrace b R₁ R₂ = (R₂.adjoint.comp (T.comp R₁)).operatorTrace`. -/
theorem quadraticTrace_eq_operatorTrace {R₁ R₂ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (b : HilbertBasis ι ℝ U) (T : H →L[ℝ] H) :
    T.quadraticTrace b R₁ R₂ = (R₂.adjoint.comp (T.comp R₁)).operatorTrace := by
  have htr : R₂.adjoint.comp (T.comp R₁) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge U U).finiteSubmodule :=
    hR₁.adjoint_comp_comp_mem_traceClass hR₂ T
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htr b, quadraticTrace_def]
  refine tsum_congr fun i ↦ ?_
  rw [comp_apply, comp_apply, adjoint_inner_right, real_inner_comm]

/-- **Self-adjoint diagonal specialization of `quadraticTrace` to `operatorTrace`.**
When `R : H →L[ℝ] H` is self-adjoint Hilbert–Schmidt and `b` is any Hilbert basis of `H`,
`T.quadraticTrace b R R = ((R.comp T).comp R).operatorTrace`. -/
theorem quadraticTrace_self_eq_operatorTrace {R : H →L[ℝ] H}
    (hR : R.IsHilbertSchmidt) (hR_sa : IsSelfAdjoint R)
    (b : HilbertBasis ι ℝ H) (T : H →L[ℝ] H) :
    T.quadraticTrace b R R = ((R.comp T).comp R).operatorTrace := by
  rw [quadraticTrace_eq_operatorTrace hR hR b T, ContinuousLinearMap.isSelfAdjoint_iff'.mp hR_sa,
    comp_assoc]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem hilbertSchmidtNorm_comp_left_le {A : H →L[ℝ] K} {R : U →L[ℝ] H}
    (hR : R.IsHilbertSchmidt) :
    (A.comp R).hilbertSchmidtNorm ≤ ‖A‖ * R.hilbertSchmidtNorm := by
  let b₀ := (exists_hilbertBasis ℝ U).choose_spec.choose
  have h := hilbertSchmidtNorm_comp_comp_le A R (ContinuousLinearMap.id ℝ U) b₀ hR
  rw [comp_id] at h
  exact h.trans (mul_le_of_le_one_right (mul_nonneg (norm_nonneg A) R.hilbertSchmidtNorm_nonneg)
    ContinuousLinearMap.norm_id_le)

omit [CompleteSpace H] in
/-- **Quantitative Cauchy–Schwarz bound for `quadraticTrace`.**
For Hilbert–Schmidt `R₁, R₂ : U →L[ℝ] H`, bounded `T : H →L[ℝ] H`, and any Hilbert basis `b` of `U`,
`|T.quadraticTrace b R₁ R₂| ≤ ‖T‖ * R₁.hilbertSchmidtNorm * R₂.hilbertSchmidtNorm`. -/
theorem abs_quadraticTrace_le {R₁ R₂ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (b : HilbertBasis ι ℝ U) (T : H →L[ℝ] H) :
    |T.quadraticTrace b R₁ R₂| ≤
      ‖T‖ * R₁.hilbertSchmidtNorm * R₂.hilbertSchmidtNorm := by
  rw [quadraticTrace_eq_hilbertSchmidtInner hR₁ hR₂ b T, ← Real.norm_eq_abs]
  exact (norm_hilbertSchmidtInner_le (hR₁.comp_left T) hR₂).trans
    (mul_le_mul_of_nonneg_right (hilbertSchmidtNorm_comp_left_le hR₁)
      R₂.hilbertSchmidtNorm_nonneg)

/-- **Quantitative Cauchy–Schwarz bound for `bilinearTrace`.**
For Hilbert–Schmidt `R₁, R₂ : U →L[ℝ] H`, bounded `B : H →L[ℝ] H →L[ℝ] ℝ`, and any Hilbert basis
`b` of `U`,
`|B.bilinearTrace b R₁ R₂| ≤ ‖B‖ * R₁.hilbertSchmidtNorm * R₂.hilbertSchmidtNorm`. -/
theorem abs_bilinearTrace_le {R₁ R₂ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (b : HilbertBasis ι ℝ U) (B : H →L[ℝ] H →L[ℝ] ℝ) :
    |B.bilinearTrace b R₁ R₂| ≤
      ‖B‖ * R₁.hilbertSchmidtNorm * R₂.hilbertSchmidtNorm := by
  rw [bilinearTrace_eq_quadraticTrace, ← InnerProductSpace.norm_bilinToOperator B]
  exact abs_quadraticTrace_le hR₁ hR₂ b (InnerProductSpace.bilinToOperator B)

/-- **Factorized Hilbert–Schmidt bound for `quadraticTrace` (Meise–Vogt weight transfer).**
If `(S₂.comp R₁)` and `(S₁.adjoint.comp R₂)` are Hilbert–Schmidt (even when `R₁` or `R₂` themselves
are not assumed Hilbert–Schmidt), then
`|(S₁.comp S₂).quadraticTrace b R₁ R₂| ≤
  (S₂.comp R₁).hilbertSchmidtNorm * (S₁.adjoint.comp R₂).hilbertSchmidtNorm`. -/
theorem abs_quadraticTrace_comp_le {S₁ : W →L[ℝ] H} {S₂ : H →L[ℝ] W}
    {R₁ R₂ : U →L[ℝ] H}
    (h₁ : (S₂.comp R₁).IsHilbertSchmidt) (h₂ : (S₁.adjoint.comp R₂).IsHilbertSchmidt)
    (b : HilbertBasis ι ℝ U) :
    |(S₁.comp S₂).quadraticTrace b R₁ R₂| ≤
      (S₂.comp R₁).hilbertSchmidtNorm * (S₁.adjoint.comp R₂).hilbertSchmidtNorm := by
  have heq : (S₁.comp S₂).quadraticTrace b R₁ R₂ =
      (S₂.comp R₁).hilbertSchmidtInner (S₁.adjoint.comp R₂) := by
    rw [quadraticTrace_def, hilbertSchmidtInner_eq_tsum h₁ h₂ b]
    refine tsum_congr fun i ↦ ?_
    rw [comp_apply, comp_apply, comp_apply, adjoint_inner_right]
  rw [heq, ← Real.norm_eq_abs]
  exact norm_hilbertSchmidtInner_le h₁ h₂

omit [CompleteSpace H] in
/-- Additivity of `quadraticTrace` in the left operator argument. -/
theorem quadraticTrace_add_left {R₁ R₁' R₂ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₁' : R₁'.IsHilbertSchmidt)
    (hR₂ : R₂.IsHilbertSchmidt) (b : HilbertBasis ι ℝ U) (T : H →L[ℝ] H) :
    T.quadraticTrace b (R₁ + R₁') R₂ =
      T.quadraticTrace b R₁ R₂ + T.quadraticTrace b R₁' R₂ := by
  rw [quadraticTrace_eq_hilbertSchmidtInner (hR₁.add hR₁') hR₂ b T, comp_add,
    hilbertSchmidtInner_add_left (hR₁.comp_left T) (hR₁'.comp_left T) hR₂,
    ← quadraticTrace_eq_hilbertSchmidtInner hR₁ hR₂ b T,
    ← quadraticTrace_eq_hilbertSchmidtInner hR₁' hR₂ b T]

omit [CompleteSpace H] in
/-- Additivity of `quadraticTrace` in the right operator argument. -/
theorem quadraticTrace_add_right {R₁ R₂ R₂' : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (hR₂' : R₂'.IsHilbertSchmidt) (b : HilbertBasis ι ℝ U) (T : H →L[ℝ] H) :
    T.quadraticTrace b R₁ (R₂ + R₂') =
      T.quadraticTrace b R₁ R₂ + T.quadraticTrace b R₁ R₂' := by
  rw [quadraticTrace_eq_hilbertSchmidtInner hR₁ (hR₂.add hR₂') b T,
    hilbertSchmidtInner_add_right (hR₁.comp_left T) hR₂ hR₂',
    ← quadraticTrace_eq_hilbertSchmidtInner hR₁ hR₂ b T,
    ← quadraticTrace_eq_hilbertSchmidtInner hR₁ hR₂' b T]

omit [CompleteSpace H] in
/-- Subtraction in the left operator argument of `quadraticTrace`. -/
theorem quadraticTrace_sub_left {R₁ R₁' R₂ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₁' : R₁'.IsHilbertSchmidt)
    (hR₂ : R₂.IsHilbertSchmidt) (b : HilbertBasis ι ℝ U) (T : H →L[ℝ] H) :
    T.quadraticTrace b (R₁ - R₁') R₂ =
      T.quadraticTrace b R₁ R₂ - T.quadraticTrace b R₁' R₂ := by
  rw [quadraticTrace_eq_hilbertSchmidtInner (hR₁.sub hR₁') hR₂ b T, comp_sub,
    hilbertSchmidtInner_sub_left (hR₁.comp_left T) (hR₁'.comp_left T) hR₂,
    ← quadraticTrace_eq_hilbertSchmidtInner hR₁ hR₂ b T,
    ← quadraticTrace_eq_hilbertSchmidtInner hR₁' hR₂ b T]

/-- **Symmetric quadratic trace difference identity.**
When `T : H →L[ℝ] H` is self-adjoint and `R₁, R₂ : U →L[ℝ] H` are Hilbert–Schmidt,
`T.quadraticTrace b R₁ R₁ - T.quadraticTrace b R₂ R₂` equals
`T.quadraticTrace b (R₁ - R₂) (R₁ + R₂)`. -/
theorem quadraticTrace_self_sub_self {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    {R₁ R₂ : U →L[ℝ] H} (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (b : HilbertBasis ι ℝ U) :
    T.quadraticTrace b R₁ R₁ - T.quadraticTrace b R₂ R₂ =
      T.quadraticTrace b (R₁ - R₂) (R₁ + R₂) := by
  rw [quadraticTrace_sub_left hR₁ hR₂ (hR₁.add hR₂) b T,
    quadraticTrace_add_right hR₁ hR₁ hR₂ b T,
    quadraticTrace_add_right hR₂ hR₁ hR₂ b T,
    quadraticTrace_comm_of_isSelfAdjoint hT b R₂ R₁]
  ring

/-- **Symmetric bilinear trace difference identity.**
When `B : H →L[ℝ] H →L[ℝ] ℝ` is symmetric and `R₁, R₂ : U →L[ℝ] H` are Hilbert–Schmidt,
`B.bilinearTrace b R₁ R₁ - B.bilinearTrace b R₂ R₂` equals
`B.bilinearTrace b (R₁ - R₂) (R₁ + R₂)`. -/
theorem bilinearTrace_self_sub_self {B : H →L[ℝ] H →L[ℝ] ℝ}
    (hB : ∀ u v : H, B u v = B v u) {R₁ R₂ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt) (b : HilbertBasis ι ℝ U) :
    B.bilinearTrace b R₁ R₁ - B.bilinearTrace b R₂ R₂ =
      B.bilinearTrace b (R₁ - R₂) (R₁ + R₂) := by
  rw [bilinearTrace_eq_quadraticTrace, bilinearTrace_eq_quadraticTrace,
    bilinearTrace_eq_quadraticTrace]
  exact quadraticTrace_self_sub_self
    ((InnerProductSpace.isSelfAdjoint_bilinToOperator_iff B).mpr hB) hR₁ hR₂ b

/-- **Quantitative Lipschitz-type bound for symmetric quadratic trace differences.**
When `T : H →L[ℝ] H` is self-adjoint and `R₁, R₂ : U →L[ℝ] H` are Hilbert–Schmidt,
`|T.quadraticTrace b R₁ R₁ - T.quadraticTrace b R₂ R₂|` is bounded by
`‖T‖ * (R₁ - R₂).hilbertSchmidtNorm * (R₁.hilbertSchmidtNorm + R₂.hilbertSchmidtNorm)`. -/
theorem abs_quadraticTrace_self_sub_self_le {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    {R₁ R₂ : U →L[ℝ] H} (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (b : HilbertBasis ι ℝ U) :
    |T.quadraticTrace b R₁ R₁ - T.quadraticTrace b R₂ R₂| ≤
      ‖T‖ * (R₁ - R₂).hilbertSchmidtNorm *
        (R₁.hilbertSchmidtNorm + R₂.hilbertSchmidtNorm) := by
  let b₀ := (exists_hilbertBasis ℝ U).choose_spec.choose
  rw [quadraticTrace_self_sub_self hT hR₁ hR₂ b]
  refine (abs_quadraticTrace_le (hR₁.sub hR₂) (hR₁.add hR₂) b T).trans ?_
  exact mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_add_le R₁ R₂ b₀ hR₁)
    (mul_nonneg (norm_nonneg T) (R₁ - R₂).hilbertSchmidtNorm_nonneg)

/-- **Spectral-factorized symmetric quadratic trace difference identity (right-shifted form).**
When `T : H →L[ℝ] H` is self-adjoint, `R₁, R₂ : U →L[ℝ] H` are Hilbert–Schmidt, and
`R₁ - R₂ = E.comp Δ` for `E : H →L[ℝ] H` and `Δ : U →L[ℝ] H`,
`T.quadraticTrace b R₁ R₁ - T.quadraticTrace b R₂ R₂ =
  (E.adjoint.comp T).quadraticTrace b (R₁ + R₂) Δ`. -/
theorem quadraticTrace_self_sub_self_eq_adjoint_comp_right {T E : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) {R₁ R₂ Δ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (hsub : R₁ - R₂ = E.comp Δ) (b : HilbertBasis ι ℝ U) :
    T.quadraticTrace b R₁ R₁ - T.quadraticTrace b R₂ R₂ =
      (E.adjoint.comp T).quadraticTrace b (R₁ + R₂) Δ := by
  rw [quadraticTrace_self_sub_self hT hR₁ hR₂ b, hsub,
    quadraticTrace_comm_of_isSelfAdjoint hT b (E.comp Δ) (R₁ + R₂),
    quadraticTrace_adjoint_comp_left]

/-- **Spectral-factorized symmetric quadratic trace difference identity (left-composed form).**
When `T : H →L[ℝ] H` is self-adjoint, `R₁, R₂ : U →L[ℝ] H` are Hilbert–Schmidt, and
`R₁ - R₂ = E.comp Δ` for `E : H →L[ℝ] H` and `Δ : U →L[ℝ] H`,
`T.quadraticTrace b R₁ R₁ - T.quadraticTrace b R₂ R₂ =
  (T.comp E).quadraticTrace b Δ (R₁ + R₂)`. -/
theorem quadraticTrace_self_sub_self_eq_comp_left {T E : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) {R₁ R₂ Δ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (hsub : R₁ - R₂ = E.comp Δ) (b : HilbertBasis ι ℝ U) :
    T.quadraticTrace b R₁ R₁ - T.quadraticTrace b R₂ R₂ =
      (T.comp E).quadraticTrace b Δ (R₁ + R₂) := by
  rw [quadraticTrace_self_sub_self hT hR₁ hR₂ b, hsub, quadraticTrace_comp_right]

/-- **Spectral-factorized symmetric quadratic trace difference identity (commuting form).**
When `T : H →L[ℝ] H` is self-adjoint, `T.comp E = E.adjoint.comp T` (for instance when `E` is
self-adjoint and commutes with `T`), `R₁, R₂ : U →L[ℝ] H` are Hilbert–Schmidt, and
`R₁ - R₂ = E.comp Δ`,
`T.quadraticTrace b R₁ R₁ - T.quadraticTrace b R₂ R₂ =
  (E.adjoint.comp T).quadraticTrace b Δ (R₁ + R₂)`. -/
theorem quadraticTrace_self_sub_self_of_sub_eq_comp {T E : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) (hcomm : T.comp E = E.adjoint.comp T)
    {R₁ R₂ Δ : U →L[ℝ] H} (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt)
    (hsub : R₁ - R₂ = E.comp Δ) (b : HilbertBasis ι ℝ U) :
    T.quadraticTrace b R₁ R₁ - T.quadraticTrace b R₂ R₂ =
      (E.adjoint.comp T).quadraticTrace b Δ (R₁ + R₂) := by
  rw [quadraticTrace_self_sub_self_eq_comp_left hT hR₁ hR₂ hsub b, hcomm]

/-- **Spectral-factorized symmetric quadratic trace difference bound.**
When `T : H →L[ℝ] H` is self-adjoint, `R₁, R₂, Δ : U →L[ℝ] H` are Hilbert–Schmidt, and
`R₁ - R₂ = E.comp Δ` for any bounded operator `E : H →L[ℝ] H` (with no self-adjointness or
commutation assumption on `E`),
`|T.quadraticTrace b R₁ R₁ - T.quadraticTrace b R₂ R₂| ≤
  ‖E.adjoint.comp T‖ * Δ.hilbertSchmidtNorm * (R₁ + R₂).hilbertSchmidtNorm`. -/
theorem abs_quadraticTrace_self_sub_self_le_of_sub_eq_comp {T E : H →L[ℝ] H}
    (hT : IsSelfAdjoint T) {R₁ R₂ Δ : U →L[ℝ] H}
    (hR₁ : R₁.IsHilbertSchmidt) (hR₂ : R₂.IsHilbertSchmidt) (hΔ : Δ.IsHilbertSchmidt)
    (hsub : R₁ - R₂ = E.comp Δ) (b : HilbertBasis ι ℝ U) :
    |T.quadraticTrace b R₁ R₁ - T.quadraticTrace b R₂ R₂| ≤
      ‖E.adjoint.comp T‖ * Δ.hilbertSchmidtNorm * (R₁ + R₂).hilbertSchmidtNorm := by
  rw [quadraticTrace_self_sub_self_eq_adjoint_comp_right hT hR₁ hR₂ hsub b]
  refine (abs_quadraticTrace_le (hR₁.add hR₂) hΔ b (E.adjoint.comp T)).trans_eq ?_
  ring

end BilinearTraceHilbertSchmidt

end ContinuousLinearMap

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private def diagTwoOp (a b : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 fun i ↦ if i = 0 then a * x 0 else b * x 1
      map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
      map_smul' c x := by ext i; fin_cases i <;> simp [mul_left_comm] }

private theorem isSelfAdjoint_diagTwoOp (a b : ℝ) : IsSelfAdjoint (diagTwoOp a b) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp [diagTwoOp, EuclideanSpace.inner_eq_star_dotProduct, mul_assoc, mul_left_comm]

/-- **Concrete `[Nontrivial]` quadratic Hessian witness on `EuclideanSpace ℝ (Fin 2)`.**
There exists a nonzero self-adjoint operator `A` on `EuclideanSpace ℝ (Fin 2)` with eigenvalues
`2` and `5` such that `ContDiff.hessianOp (fun x ↦ (1 / 2) * ⟪A x, x⟫_ℝ) x = A` at every `x`. -/
theorem ContDiff.hessianOp_half_inner_self_euclid_two :
    ∃ A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      A ≠ 0 ∧ IsSelfAdjoint A ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        ContDiff.hessianOp (fun y ↦ (1 / 2 : ℝ) * ⟪A y, y⟫_ℝ) x = A) ∧
      A (EuclideanSpace.single 0 1) 0 = 2 ∧
      A (EuclideanSpace.single 1 1) 1 = 5 := by
  refine ⟨diagTwoOp 2 5, ?_, isSelfAdjoint_diagTwoOp 2 5,
    ContDiff.hessianOp_half_inner_self_of_isSelfAdjoint (isSelfAdjoint_diagTwoOp 2 5), ?_, ?_⟩
  · intro h0
    have h := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      L (EuclideanSpace.single 0 1) 0) h0
    simp [diagTwoOp] at h
  · simp [diagTwoOp]
  · simp [diagTwoOp]

/-- **Concrete `[Nontrivial]` `quadraticTrace` witness on `EuclideanSpace ℝ (Fin 2)`.**
On `EuclideanSpace ℝ (Fin 2)` equipped with its standard Hilbert basis, for `T = diag(2, 5)` and
`R = diag(3, 4)`, `T.quadraticTrace b R R = 98` (`= 2 * 3^2 + 5 * 4^2`). -/
theorem ContinuousLinearMap.quadraticTrace_diag_euclid_two :
    ∃ (T R : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsSelfAdjoint T ∧ R.IsHilbertSchmidt ∧
      T.quadraticTrace (EuclideanSpace.basisFun (Fin 2) ℝ).toHilbertBasis R R = 98 := by
  refine ⟨diagTwoOp 2 5, diagTwoOp 3 4, isSelfAdjoint_diagTwoOp 2 5,
    ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _, ?_⟩
  rw [ContinuousLinearMap.quadraticTrace_def, tsum_fintype, Fin.sum_univ_two]
  simp [diagTwoOp, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_eq_star_dotProduct]
  norm_num

/-- **Concrete `[Nontrivial]` non-symmetric bilinear witness on `EuclideanSpace ℝ (Fin 2)`.**
The bounded bilinear form `B u v = u 0 * v 1` on `EuclideanSpace ℝ (Fin 2)` is non-symmetric, and
its Riesz operator `InnerProductSpace.bilinToOperator B` is NOT self-adjoint. -/
theorem InnerProductSpace.exists_not_isSelfAdjoint_bilinToOperator_fin_two :
    ∃ B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      B ≠ 0 ∧ ¬ IsSelfAdjoint (InnerProductSpace.bilinToOperator B) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (innerSL ℝ e₀).smulRight (innerSL ℝ e₁)
  have horth : ⟪e₀, e₁⟫_ℝ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right]
  refine ⟨B, ?_, ?_⟩
  · intro h0
    have h := congrArg
      (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L e₀ e₁) h0
    simp [B, e₀, e₁] at h
  · rw [InnerProductSpace.isSelfAdjoint_bilinToOperator_iff]
    intro hsymm
    have h := hsymm e₀ e₁
    simp [B, horth, e₀, e₁] at h

end Witnesses

end
