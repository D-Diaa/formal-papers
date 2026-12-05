/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.ModelSpace.CompressedShift
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic

/-!
# Truncated Toeplitz Operators on Hardy Model Spaces

This module develops Sarason's theory of truncated Toeplitz operators on Hardy model spaces
$K_\theta \subseteq H^2(\mathbb{T})$, together with complex symmetry via the canonical
model conjugation $C_\theta$, interior rank-one truncated Toeplitz operators
$k_w^\theta \otimes C_\theta k_w^\theta$, and Garcia's symmetric matrix representation in a
$C$-real orthonormal basis.

## Main declarations

- `HardyModelSpace.modelL2Projection`, `HardyModelSpace.inner_modelL2Projection_eq`,
  `HardyModelSpace.modelL2Projection_coe`,
  `HardyModelSpace.modelL2Projection_smul_eq_compressedMultiplier`,
  `HardyModelSpace.adjoint_compressedMultiplier`: ambient $L^2(\mathbb{T})$ projection onto
  $K_\theta$ and adjoints of compressed multipliers.
- `HardyModelSpace.IsTruncatedToeplitzOp`, `HardyModelSpace.truncatedToeplitzSubmodule`,
  `HardyModelSpace.isTruncatedToeplitzOp_compressedMultiplier`: truncated Toeplitz operators
  with $L^2(\mathbb{T})$ symbols and their complex linear subspace.
- `HardyModelSpace.modelConjugationEquiv`,
  `HardyModelSpace.isConjugation_modelConjugationEquiv`,
  `HardyModelSpace.isCSymmetric_compressedMultiplier`,
  `HardyModelSpace.isComplexSymmetric_compressedMultiplier`,
  `HardyModelSpace.isCSymmetric_of_isTruncatedToeplitzOp_of_forall_memLp_top`,
  `HardyModelSpace.isComplexSymmetric_of_isTruncatedToeplitzOp_of_forall_memLp_top`:
  the canonical antiunitary conjugation $C_\theta$ and complex symmetry of compressed
  multipliers and truncated Toeplitz operators.
- `HardyModelSpace.inner_modelConjugation_modelReproducingKernel`,
  `HardyModelSpace.rankOne_modelReproducingKernel_modelConjugation_mem_truncatedToeplitzSubmodule`:
  conjugate-kernel evaluation and membership of interior rank-one operators
  $k_w^\theta \otimes C_\theta k_w^\theta$ in the truncated Toeplitz space.
- `HardyModelSpace.IsCRealBasis`, `HardyModelSpace.toMatrix_apply_eq_inner`,
  `HardyModelSpace.toMatrix_rankOne_apply`,
  `HardyModelSpace.isSymm_toMatrix_of_isCSymmetric_of_isCRealBasis`:
  $C$-real orthonormal bases and symmetric matrix representation of $C$-symmetric operators.
-/

public section
noncomputable section

open MeasureTheory Filter Metric
open PaperLib
open scoped ENNReal InnerProductSpace ComplexConjugate Topology

namespace HardyModelSpace

open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev LinfT := Lp ℂ ∞ μT

private lemma coe_modelConj_raw_ae (θ : LinfT) (f : HardySpace) :
    ((θ • (fourierLp (T := 1) ∞ (-1) • star (f : L2T)) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ θ t * fourier (T := 1) (-1) t * starRingEnd ℂ ((f : L2T) t) := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) θ (fourierLp (T := 1) ∞ (-1) • star (f : L2T)),
    Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ (-1)) (star (f : L2T)),
    Lp.coeFn_star (f : L2T), coeFn_fourierLp (T := 1) ∞ (-1)] with t h1 h2 hs hm1
  rw [h1, Pi.smul_apply', h2, Pi.smul_apply', hs, hm1, Pi.star_apply, smul_eq_mul, smul_eq_mul,
    RCLike.star_def]
  ring

private lemma coe_hardyBasis_zero_ae :
    (((hardyBasis 0 : HardySpace) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] fun _ ↦ (1 : ℂ) := by
  rw [coe_hardyBasis, coe_fourierBasis]
  filter_upwards [coeFn_fourierLp (T := 1) 2 0] with t ht
  simpa only [Nat.cast_zero, fourier_zero] using ht

private lemma norm_adjoint_hardyShift_le_one :
    ‖ContinuousLinearMap.adjoint hardyShift‖ ≤ 1 := by
  rw [LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul, norm_hardyShift_apply]

private lemma diskFunction_sub_aux {x y : HardySpace} {w : ℂ} (hw : ‖w‖ < 1) :
    (x - y).diskFunction w = x.diskFunction w - y.diskFunction w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ y, HardySpace.diskFunction_add _ _ hw,
    HardySpace.diskFunction_smul, neg_one_mul, sub_eq_add_neg]

private lemma diskFunction_hardyBasis_zero_aux (w : ℂ) :
    (hardyBasis 0).diskFunction w = 1 := by
  simp [HardySpace.diskFunction_hardyBasis]

/-! ### Ambient $L^2(\mathbb{T})$ Projection onto $K_\theta$ -/

section AmbientProjection

/-- The ambient orthogonal projection $P_\theta^{L^2} \colon L^2(\mathbb{T}) \to K_\theta$,
formed by composing the Hardy projection $L^2(\mathbb{T}) \to H^2(\mathbb{T})$ with the model
space projection $H^2(\mathbb{T}) \to K_\theta$. -/
def modelL2Projection (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ] hardyModelSpace θ :=
  (hardyModelSpace θ).orthogonalProjectionOnto ∘L hardySubmodule.orthogonalProjectionOnto

/-- Definitional formula for `HardyModelSpace.modelL2Projection`. -/
theorem modelL2Projection_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    modelL2Projection θ =
      (hardyModelSpace θ).orthogonalProjectionOnto ∘L hardySubmodule.orthogonalProjectionOnto :=
  (rfl)

/-- Inner product characterization of `HardyModelSpace.modelL2Projection`:
$\langle g, P_\theta^{L^2} h \rangle_{K_\theta} = \langle g, h \rangle_{L^2}$. -/
theorem inner_modelL2Projection_eq (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (g : hardyModelSpace θ) (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    ⟪g, modelL2Projection θ h⟫_ℂ =
      ⟪((g : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))), h⟫_ℂ := by
  rw [modelL2Projection_def, ContinuousLinearMap.comp_apply,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- `HardyModelSpace.modelL2Projection` acts as the identity on vectors already in $K_\theta$. -/
@[simp]
theorem modelL2Projection_coe (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : hardyModelSpace θ) :
    modelL2Projection θ ((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = f := by
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [inner_modelL2Projection_eq]
  rfl

/-- Ambient projection of $\varphi \cdot f$ reproduces the compressed multiplier
$\varphi(S_\theta) f$. -/
theorem modelL2Projection_smul_eq_compressedMultiplier
    (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (f : hardyModelSpace θ) :
    modelL2Projection θ (φ • ((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) =
      compressedMultiplier θ φ f := by
  rw [modelL2Projection_def, ContinuousLinearMap.comp_apply, compressedMultiplier_apply,
    toeplitz_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Lp.multiplicationOperator_apply]

/-- Adjoint formula for compressed multipliers:
$\varphi(S_\theta)^* = \bar{\varphi}(S_\theta)$. -/
theorem adjoint_compressedMultiplier (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.adjoint (compressedMultiplier θ φ) =
      compressedMultiplier θ (star φ) := by
  rw [compressedMultiplier_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto, adjoint_toeplitz,
    ContinuousLinearMap.comp_assoc, compressedMultiplier_def]

end AmbientProjection

/-! ### Truncated Toeplitz Operators -/

section TruncatedToeplitzOps

/-- A bounded operator $A \in \mathcal{B}(K_\theta)$ is a *truncated Toeplitz operator* (Sarason
2007) if there exists a symbol $\varphi \in L^2(\mathbb{T})$ such that
$A f = P_\theta^{L^2}(f \varphi)$ for every bounded function $f \in K_\theta \cap L^\infty$. -/
def IsTruncatedToeplitzOp (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (A : hardyModelSpace θ →L[ℂ] hardyModelSpace θ) : Prop :=
  ∃ φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)),
    ∀ (f : hardyModelSpace θ) (fInf : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
      (fInf : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        (((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) →
      A f = modelL2Projection θ (fInf • φ)

/-- Definitional expansion of `HardyModelSpace.IsTruncatedToeplitzOp`. -/
theorem isTruncatedToeplitzOp_def (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (A : hardyModelSpace θ →L[ℂ] hardyModelSpace θ) :
    IsTruncatedToeplitzOp θ A =
      (∃ φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)),
        ∀ (f : hardyModelSpace θ) (fInf : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
          (fInf : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
            (((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) →
          A f = modelL2Projection θ (fInf • φ)) :=
  (rfl)

/-- Unfolding equivalence for `HardyModelSpace.IsTruncatedToeplitzOp`. -/
@[simp]
theorem isTruncatedToeplitzOp_iff (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (A : hardyModelSpace θ →L[ℂ] hardyModelSpace θ) :
    IsTruncatedToeplitzOp θ A ↔
      ∃ φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)),
        ∀ (f : hardyModelSpace θ) (fInf : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
          (fInf : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
            (((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) →
          A f = modelL2Projection θ (fInf • φ) :=
  Iff.rfl

/-- Every compressed multiplier $\varphi(S_\theta)$ with $\varphi \in L^\infty(\mathbb{T})$ is a
truncated Toeplitz operator. -/
theorem isTruncatedToeplitzOp_compressedMultiplier
    (θ φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsTruncatedToeplitzOp θ (compressedMultiplier θ φ) := by
  refine ⟨φ • ((hardyBasis 0 : HardySpace) : L2T), fun f fInf hfInf ↦ ?_⟩
  rw [← modelL2Projection_smul_eq_compressedMultiplier]
  congr 1
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) φ ((f : HardySpace) : L2T),
    Lp.coeFn_lpSMul (r := 2) fInf (φ • ((hardyBasis 0 : HardySpace) : L2T)),
    Lp.coeFn_lpSMul (r := 2) φ ((hardyBasis 0 : HardySpace) : L2T),
    coe_hardyBasis_zero_ae, hfInf] with t h1 h2 h3 h0 hf
  rw [h1, h2, Pi.smul_apply', Pi.smul_apply', h3, Pi.smul_apply', h0, hf, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- The zero operator on $K_\theta$ is a truncated Toeplitz operator. -/
theorem isTruncatedToeplitzOp_zero (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsTruncatedToeplitzOp θ (0 : hardyModelSpace θ →L[ℂ] hardyModelSpace θ) := by
  refine ⟨0, fun f fInf _ ↦ ?_⟩
  rw [← Lp.multiplicationOperator_apply, map_zero, map_zero, zero_apply]

/-- The identity operator on $K_\theta$ is a truncated Toeplitz operator. -/
theorem isTruncatedToeplitzOp_one (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsTruncatedToeplitzOp θ (1 : hardyModelSpace θ →L[ℂ] hardyModelSpace θ) := by
  have h1 : (1 : hardyModelSpace θ →L[ℂ] hardyModelSpace θ) = compressedMultiplier θ 1 :=
    (compressedMultiplier_one θ).symm
  rw [h1]
  exact isTruncatedToeplitzOp_compressedMultiplier θ 1

/-- The sum of two truncated Toeplitz operators is a truncated Toeplitz operator. -/
theorem isTruncatedToeplitzOp_add {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {A B : hardyModelSpace θ →L[ℂ] hardyModelSpace θ}
    (hA : IsTruncatedToeplitzOp θ A) (hB : IsTruncatedToeplitzOp θ B) :
    IsTruncatedToeplitzOp θ (A + B) := by
  obtain ⟨φA, hφA⟩ := hA
  obtain ⟨φB, hφB⟩ := hB
  refine ⟨φA + φB, fun f fInf hfInf ↦ ?_⟩
  rw [add_apply, hφA f fInf hfInf, hφB f fInf hfInf, ← map_add,
    ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
    ← Lp.multiplicationOperator_apply, ← map_add]

/-- A complex scalar multiple of a truncated Toeplitz operator is a truncated Toeplitz
operator. -/
theorem isTruncatedToeplitzOp_smul {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (c : ℂ) {A : hardyModelSpace θ →L[ℂ] hardyModelSpace θ}
    (hA : IsTruncatedToeplitzOp θ A) :
    IsTruncatedToeplitzOp θ (c • A) := by
  obtain ⟨φ, hφ⟩ := hA
  refine ⟨c • φ, fun f fInf hfInf ↦ ?_⟩
  rw [smul_apply, hφ f fInf hfInf, ← map_smul,
    ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply, ← map_smul]

/-- The negation of a truncated Toeplitz operator is a truncated Toeplitz operator. -/
theorem isTruncatedToeplitzOp_neg {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {A : hardyModelSpace θ →L[ℂ] hardyModelSpace θ}
    (hA : IsTruncatedToeplitzOp θ A) :
    IsTruncatedToeplitzOp θ (-A) := by
  obtain ⟨φ, hφ⟩ := hA
  refine ⟨-φ, fun f fInf hfInf ↦ ?_⟩
  rw [neg_apply, hφ f fInf hfInf, ← map_neg,
    ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply, ← map_neg]

/-- The difference of two truncated Toeplitz operators is a truncated Toeplitz operator. -/
theorem isTruncatedToeplitzOp_sub {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {A B : hardyModelSpace θ →L[ℂ] hardyModelSpace θ}
    (hA : IsTruncatedToeplitzOp θ A) (hB : IsTruncatedToeplitzOp θ B) :
    IsTruncatedToeplitzOp θ (A - B) := by
  rw [sub_eq_add_neg]
  exact isTruncatedToeplitzOp_add hA (isTruncatedToeplitzOp_neg hB)

/-- The complex linear subspace $\mathcal{T}_\theta \subseteq \mathcal{B}(K_\theta)$ of all
truncated Toeplitz operators on $K_\theta$. -/
def truncatedToeplitzSubmodule (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Submodule ℂ (hardyModelSpace θ →L[ℂ] hardyModelSpace θ) where
  carrier := {A | IsTruncatedToeplitzOp θ A}
  zero_mem' := isTruncatedToeplitzOp_zero θ
  add_mem' hA hB := isTruncatedToeplitzOp_add hA hB
  smul_mem' c _ hA := isTruncatedToeplitzOp_smul c hA

/-- Membership in `HardyModelSpace.truncatedToeplitzSubmodule` is equivalent to
`HardyModelSpace.IsTruncatedToeplitzOp`. -/
@[simp]
theorem mem_truncatedToeplitzSubmodule_iff (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (A : hardyModelSpace θ →L[ℂ] hardyModelSpace θ) :
    A ∈ truncatedToeplitzSubmodule θ ↔ IsTruncatedToeplitzOp θ A :=
  Iff.rfl

end TruncatedToeplitzOps

/-! ### Canonical Conjugation and Complex Symmetry -/

section ComplexSymmetry

/-- The canonical antiunitary conjugation $C_\theta \colon K_\theta \simeq_{\mathbb{C}}^\star
K_\theta$, lifting `HardyModelSpace.modelConjugation` to a conjugate-linear isometric
equivalence. -/
def modelConjugationEquiv (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hθ : IsInnerMultiplier θ) :
    hardyModelSpace θ ≃ₗᵢ⋆[ℂ] hardyModelSpace θ :=
  InnerProductSpace.conjugationOfInvolutiveIsometry
    (modelConjugation θ hθ).toLinearMap
    (modelConjugation_modelConjugation hθ)
    (modelConjugation θ hθ).norm_map

/-- Evaluation of `HardyModelSpace.modelConjugationEquiv`. -/
@[simp]
theorem modelConjugationEquiv_apply (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hθ : IsInnerMultiplier θ) (f : hardyModelSpace θ) :
    modelConjugationEquiv θ hθ f = modelConjugation θ hθ f :=
  (rfl)

/-- The inverse of `HardyModelSpace.modelConjugationEquiv` is `HardyModelSpace.modelConjugation`. -/
@[simp]
theorem modelConjugationEquiv_symm_apply (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hθ : IsInnerMultiplier θ) (f : hardyModelSpace θ) :
    (modelConjugationEquiv θ hθ).symm f = modelConjugation θ hθ f :=
  (rfl)

/-- `HardyModelSpace.modelConjugationEquiv` is an antiunitary conjugation ($C_\theta^2 = I$). -/
theorem isConjugation_modelConjugationEquiv (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hθ : IsInnerMultiplier θ) :
    InnerProductSpace.IsConjugation (modelConjugationEquiv θ hθ) :=
  InnerProductSpace.isConjugation_conjugationOfInvolutiveIsometry _ _ _

/-- Every compressed multiplier $\varphi(S_\theta)$ is $C_\theta$-symmetric (Sarason 2007,
Lemma 2.1). -/
theorem isCSymmetric_compressedMultiplier (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hθ : IsInnerMultiplier θ) (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.IsCSymmetric (modelConjugationEquiv θ hθ)
      (compressedMultiplier θ φ) := by
  rw [(isConjugation_modelConjugationEquiv θ hθ).isCSymmetric_iff_inner]
  intro f g
  simp only [modelConjugationEquiv_apply, ← modelL2Projection_smul_eq_compressedMultiplier,
    inner_modelL2Projection_eq]
  simp_rw [coe_modelConjugation_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coe_modelConj_raw_ae θ (f : HardySpace),
    coe_modelConj_raw_ae θ (g : HardySpace),
    Lp.coeFn_lpSMul (r := 2) φ ((g : HardySpace) : L2T),
    Lp.coeFn_lpSMul (r := 2) φ ((f : HardySpace) : L2T)] with t hcf hcg hφg hφf
  rw [hcf, hcg, hφg, hφf, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]
  ring

/-- Every compressed multiplier $\varphi(S_\theta)$ is a complex symmetric operator. -/
theorem isComplexSymmetric_compressedMultiplier (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hθ : IsInnerMultiplier θ) (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ContinuousLinearMap.IsComplexSymmetric (compressedMultiplier θ φ) :=
  ⟨modelConjugationEquiv θ hθ, isConjugation_modelConjugationEquiv θ hθ,
    isCSymmetric_compressedMultiplier θ hθ φ⟩

/-- When every function in $K_\theta$ is essentially bounded (for instance, in every
finite-dimensional model space), every truncated Toeplitz operator on $K_\theta$ is
$C_\theta$-symmetric. -/
theorem isCSymmetric_of_isTruncatedToeplitzOp_of_forall_memLp_top
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (hInf : ∀ f : hardyModelSpace θ,
      ∃ fInf : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        (fInf : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
          (((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ))
    {A : hardyModelSpace θ →L[ℂ] hardyModelSpace θ} (hA : IsTruncatedToeplitzOp θ A) :
    ContinuousLinearMap.IsCSymmetric (modelConjugationEquiv θ hθ) A := by
  obtain ⟨φ, hφ⟩ := hA
  rw [(isConjugation_modelConjugationEquiv θ hθ).isCSymmetric_iff_inner]
  intro f g
  obtain ⟨fInf, hfInf⟩ := hInf f
  obtain ⟨gInf, hgInf⟩ := hInf g
  rw [hφ g gInf hgInf, hφ f fInf hfInf, modelConjugationEquiv_apply, modelConjugationEquiv_apply,
    inner_modelL2Projection_eq, inner_modelL2Projection_eq]
  simp_rw [coe_modelConjugation_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coe_modelConj_raw_ae θ (f : HardySpace),
    coe_modelConj_raw_ae θ (g : HardySpace),
    Lp.coeFn_lpSMul (r := 2) gInf φ, Lp.coeFn_lpSMul (r := 2) fInf φ,
    hfInf, hgInf] with t hcf hcg hgp hfp hf hg
  rw [hcf, hcg, hgp, hfp, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, hf, hg]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_conj]
  ring

/-- When every function in $K_\theta$ is essentially bounded, every truncated Toeplitz operator on
$K_\theta$ is complex symmetric. -/
theorem isComplexSymmetric_of_isTruncatedToeplitzOp_of_forall_memLp_top
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (hInf : ∀ f : hardyModelSpace θ,
      ∃ fInf : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        (fInf : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
          (((f : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ))
    {A : hardyModelSpace θ →L[ℂ] hardyModelSpace θ} (hA : IsTruncatedToeplitzOp θ A) :
    ContinuousLinearMap.IsComplexSymmetric A :=
  ⟨modelConjugationEquiv θ hθ, isConjugation_modelConjugationEquiv θ hθ,
    isCSymmetric_of_isTruncatedToeplitzOp_of_forall_memLp_top hθ hInf hA⟩

end ComplexSymmetry

/-! ### Interior Rank-One Truncated Toeplitz Operators -/

section RankOneTTO

/-- Conjugate-kernel evaluation formula:
$\langle C_\theta k_w^\theta, f \rangle = \overline{F_{C_\theta f}(w)}$ for every $w \in \mathbb{D}$
and $f \in K_\theta$. -/
theorem inner_modelConjugation_modelReproducingKernel
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (w : Metric.ball (0 : ℂ) 1) (f : hardyModelSpace θ) :
    ⟪modelConjugation θ hθ (modelReproducingKernel θ w), f⟫_ℂ =
      starRingEnd ℂ ((modelConjugation θ hθ f : HardySpace).diskFunction w) := by
  conv_lhs => rw [← modelConjugation_modelConjugation hθ f]
  rw [inner_modelConjugation, ← inner_conj_symm, inner_modelReproducingKernel]

private lemma ae_reproducingKernel_eq (w : Metric.ball (0 : ℂ) 1) :
    ((HardySpace.reproducingKernel w : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ (1 - starRingEnd ℂ (w : ℂ) * fourier (T := 1) 1 t)⁻¹ := by
  have hrel : HardySpace.reproducingKernel w -
      starRingEnd ℂ (w : ℂ) • hardyShift (HardySpace.reproducingKernel w) = hardyBasis 0 := by
    apply hardyBasis.repr.injective
    ext n
    rcases n with _ | k
    · simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, HardySpace.hardyBasis_repr_reproducingKernel, pow_zero,
        HilbertBasis.repr_self, lp.coeFn_single, Pi.single_eq_same]
      have h0 : hardyBasis.repr (hardyShift (HardySpace.reproducingKernel w)) 0 = 0 := by
        rw [hardyBasis_repr, coe_hardyShift_apply, fourierCoeff_fourierLp_smul, Nat.cast_zero,
          zero_sub]
        exact (mem_hardySubmodule_iff _).mp (HardySpace.reproducingKernel w).property (-1)
          (by omega)
      rw [h0, mul_zero, sub_zero]
    · simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, HardySpace.hardyBasis_repr_reproducingKernel, HilbertBasis.repr_self,
        lp.coeFn_single, Pi.single_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte]
      have hs : hardyBasis.repr (hardyShift (HardySpace.reproducingKernel w)) (k + 1) =
          hardyBasis.repr (HardySpace.reproducingKernel w) k := by
        rw [hardyBasis_repr, hardyBasis_repr, coe_hardyShift_apply, fourierCoeff_fourierLp_smul]
        congr 1
        push_cast
        ring
      rw [hs, HardySpace.hardyBasis_repr_reproducingKernel, pow_succ', sub_self]
  have hrel_l2 : (HardySpace.reproducingKernel w : L2T) -
      starRingEnd ℂ (w : ℂ) • (fourierLp (T := 1) ∞ 1 • (HardySpace.reproducingKernel w : L2T)) =
      ((hardyBasis 0 : HardySpace) : L2T) := by
    have := congrArg (fun u : HardySpace ↦ (u : L2T)) hrel
    simpa only [Submodule.coe_sub, Submodule.coe_smul, coe_hardyShift_apply] using this
  have hrel_ae : (((HardySpace.reproducingKernel w : L2T) -
        starRingEnd ℂ (w : ℂ) • (fourierLp (T := 1) ∞ 1 • (HardySpace.reproducingKernel w : L2T)) :
          L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      (((hardyBasis 0 : HardySpace) : L2T) : UnitAddCircle → ℂ) :=
    Filter.EventuallyEq.of_eq (congrArg (fun u : L2T ↦ (u : UnitAddCircle → ℂ)) hrel_l2)
  filter_upwards [hrel_ae,
    Lp.coeFn_sub (HardySpace.reproducingKernel w : L2T)
      (starRingEnd ℂ (w : ℂ) • (fourierLp (T := 1) ∞ 1 • (HardySpace.reproducingKernel w : L2T))),
    Lp.coeFn_smul (starRingEnd ℂ (w : ℂ))
      (fourierLp (T := 1) ∞ 1 • (HardySpace.reproducingKernel w : L2T)),
    Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ 1) (HardySpace.reproducingKernel w : L2T),
    coeFn_fourierLp (T := 1) ∞ 1, coe_hardyBasis_zero_ae]
    with t heq hsub hsm hmul hf1 h0
  have hpt : (1 - starRingEnd ℂ (w : ℂ) * fourier (T := 1) 1 t) *
      (HardySpace.reproducingKernel w : L2T) t = 1 := by
    have hval : (HardySpace.reproducingKernel w : L2T) t -
        starRingEnd ℂ (w : ℂ) * (fourier (T := 1) 1 t *
          (HardySpace.reproducingKernel w : L2T) t) = 1 := by
      have h1 := heq
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hmul, Pi.smul_apply', hf1,
        smul_eq_mul, h0] at h1
      exact h1
    linear_combination hval
  exact eq_inv_of_mul_eq_one_right hpt

private lemma exists_shift_sub_smul_eq (f : HardySpace) (w : Metric.ball (0 : ℂ) 1) :
    ∃ h : HardySpace,
      hardyShift h - (w : ℂ) • h = f - f.diskFunction w • hardyBasis 0 := by
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.2
  have hnorm : ‖(w : ℂ) • ContinuousLinearMap.adjoint hardyShift‖ < 1 := by
    calc ‖(w : ℂ) • ContinuousLinearMap.adjoint hardyShift‖
        = ‖(w : ℂ)‖ * ‖ContinuousLinearMap.adjoint hardyShift‖ := norm_smul _ _
      _ ≤ ‖(w : ℂ)‖ * 1 :=
          mul_le_mul_of_nonneg_left norm_adjoint_hardyShift_le_one (norm_nonneg _)
      _ < 1 := by linarith
  have hunit : IsUnit (1 - (w : ℂ) • ContinuousLinearMap.adjoint hardyShift) :=
    isUnit_one_sub_of_norm_lt_one hnorm
  let h : HardySpace :=
    Ring.inverse (1 - (w : ℂ) • ContinuousLinearMap.adjoint hardyShift)
      (ContinuousLinearMap.adjoint hardyShift f)
  have hinv : (1 - (w : ℂ) • ContinuousLinearMap.adjoint hardyShift) h =
      ContinuousLinearMap.adjoint hardyShift f := by
    change ((1 - (w : ℂ) • ContinuousLinearMap.adjoint hardyShift) *
        Ring.inverse (1 - (w : ℂ) • ContinuousLinearMap.adjoint hardyShift))
        (ContinuousLinearMap.adjoint hardyShift f) = _
    rw [Ring.mul_inverse_cancel _ hunit]
    rfl
  have hdiff : h - (w : ℂ) • ContinuousLinearMap.adjoint hardyShift h =
      ContinuousLinearMap.adjoint hardyShift f := by
    simpa only [sub_apply, one_apply_eq_self, smul_apply] using hinv
  have hshift : hardyShift h - (w : ℂ) • h =
      f - (hardyBasis.repr f 0 + (w : ℂ) * hardyBasis.repr h 0) • hardyBasis 0 := by
    have hs := congrArg hardyShift hdiff
    rw [map_sub, map_smul, hardyShift_adjoint_hardyShift, hardyShift_adjoint_hardyShift,
      smul_sub, smul_smul] at hs
    rw [add_smul, sub_add_eq_sub_sub]
    have hs' : hardyShift h - (w : ℂ) • h +
        ((w : ℂ) * hardyBasis.repr h 0) • hardyBasis 0 =
        f - hardyBasis.repr f 0 • hardyBasis 0 := by
      simpa only [sub_sub_eq_add_sub, add_sub_right_comm] using hs
    exact eq_sub_of_add_eq hs'
  have heval : hardyBasis.repr f 0 + (w : ℂ) * hardyBasis.repr h 0 = f.diskFunction w := by
    have h0 := congrArg (fun u : HardySpace ↦ u.diskFunction w) hshift
    rw [diskFunction_sub_aux hw, diskFunction_sub_aux hw, diskFunction_hardyShift h hw,
      HardySpace.diskFunction_smul, HardySpace.diskFunction_smul,
      diskFunction_hardyBasis_zero_aux, mul_one, sub_self] at h0
    exact (sub_eq_zero.mp h0.symm).symm
  exact ⟨h, heval ▸ hshift⟩

private lemma modelL2Projection_rankOneSymbol_hardyBasis_zero
    {θ : LinfT} (hθ : IsInnerMultiplier θ) (w : Metric.ball (0 : ℂ) 1)
    (φ : LinfT)
    (hφ_ae : (φ : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ θ t / (fourier (T := 1) 1 t - (w : ℂ))) :
    modelL2Projection θ (φ • ((hardyBasis 0 : HardySpace) : L2T)) =
      modelConjugation θ hθ (modelReproducingKernel θ w) := by
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.2
  have hden_ne (t : UnitAddCircle) : fourier (T := 1) 1 t - (w : ℂ) ≠ 0 := by
    intro h0
    have h1 := norm_sub_norm_le (fourier (T := 1) 1 t) (w : ℂ)
    rw [h0, norm_zero, fourier_apply, Circle.norm_coe] at h1
    linarith
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [inner_modelL2Projection_eq]
  have hrhs :
      ⟪g, modelConjugation θ hθ (modelReproducingKernel θ w)⟫_ℂ =
        ⟪(HardySpace.reproducingKernel w : L2T),
          (((modelConjugation θ hθ g : hardyModelSpace θ) : HardySpace) : L2T)⟫_ℂ := by
    conv_lhs => rw [← modelConjugation_modelConjugation hθ g]
    rw [inner_modelConjugation, inner_modelReproducingKernel,
      ← HardySpace.inner_reproducingKernel]
    rfl
  rw [hrhs, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) φ ((hardyBasis 0 : HardySpace) : L2T),
    hφ_ae, coe_hardyBasis_zero_ae, coe_modelConj_raw_ae θ (g : HardySpace),
    ae_reproducingKernel_eq w] with t hφ0 hφt h0 hcg hkt
  rw [hφ0, Pi.smul_apply', smul_eq_mul, hφt, h0, mul_one, coe_modelConjugation_apply, hcg, hkt]
  simp only [RCLike.inner_apply, map_inv₀, map_sub, map_one, map_mul, Complex.conj_conj]
  have hconj1 : starRingEnd ℂ (fourier (T := 1) 1 t) = fourier (T := 1) (-1) t :=
    (fourier_neg (T := 1) (n := 1) (x := t)).symm
  have hfe : fourier (T := 1) 1 t * fourier (T := 1) (-1) t = 1 := by
    rw [← hconj1, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, fourier_apply,
      Circle.norm_coe, one_pow, Complex.ofReal_one]
  have hfac : 1 - (w : ℂ) * starRingEnd ℂ (fourier (T := 1) 1 t) =
      fourier (T := 1) (-1) t * (fourier (T := 1) 1 t - (w : ℂ)) := by
    rw [hconj1]
    linear_combination -hfe
  have hne_m1 : fourier (T := 1) (-1) t ≠ 0 := by
    intro hm
    rw [hm, mul_zero] at hfe
    exact zero_ne_one hfe
  rw [hfac, mul_inv, div_eq_mul_inv]
  field_simp [hne_m1, hden_ne t]

private lemma compressedMultiplier_rankOneSymbol_apply
    {θ : LinfT} (hθ : IsInnerMultiplier θ) (w : Metric.ball (0 : ℂ) 1)
    (φ : LinfT)
    (hφ_ae : (φ : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ θ t / (fourier (T := 1) 1 t - (w : ℂ)))
    (f : hardyModelSpace θ) :
    compressedMultiplier θ φ f =
      ⟪modelReproducingKernel θ w, f⟫_ℂ •
        modelConjugation θ hθ (modelReproducingKernel θ w) := by
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.2
  have hden_ne (t : UnitAddCircle) : fourier (T := 1) 1 t - (w : ℂ) ≠ 0 := by
    intro h0
    have h1 := norm_sub_norm_le (fourier (T := 1) 1 t) (w : ℂ)
    rw [h0, norm_zero, fourier_apply, Circle.norm_coe] at h1
    linarith
  have hproj0 := modelL2Projection_rankOneSymbol_hardyBasis_zero hθ w φ hφ_ae
  obtain ⟨h, hh⟩ := exists_shift_sub_smul_eq (f : HardySpace) w
  set fw : ℂ := (f : HardySpace).diskFunction w
  set e0 : L2T := ((hardyBasis 0 : HardySpace) : L2T)
  have hh_l2 :
      fourierLp (T := 1) ∞ 1 • (h : L2T) - (w : ℂ) • (h : L2T) =
        ((f : HardySpace) : L2T) - fw • e0 := by
    have := congrArg (fun u : HardySpace ↦ (u : L2T)) hh
    simpa only [Submodule.coe_sub, Submodule.coe_smul, coe_hardyShift_apply] using this
  have hh_ae : ((fourierLp (T := 1) ∞ 1 • (h : L2T) - (w : ℂ) • (h : L2T) : L2T) :
        UnitAddCircle → ℂ) =ᵐ[μT] (((f : HardySpace) : L2T) - fw • e0 : L2T) :=
    Filter.EventuallyEq.of_eq (congrArg (fun u : L2T ↦ (u : UnitAddCircle → ℂ)) hh_l2)
  have hlhs_ae : ((fourierLp (T := 1) ∞ 1 • (h : L2T) - (w : ℂ) • (h : L2T) : L2T) :
        UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ (fourier (T := 1) 1 t - (w : ℂ)) * (h : L2T) t := by
    filter_upwards [Lp.coeFn_sub (fourierLp (T := 1) ∞ 1 • (h : L2T)) ((w : ℂ) • (h : L2T)),
      Lp.coeFn_smul (w : ℂ) (h : L2T),
      Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ 1) (h : L2T),
      coeFn_fourierLp (T := 1) ∞ 1] with t hsub hsw hfh hf1
    rw [hsub, Pi.sub_apply, hsw, Pi.smul_apply, smul_eq_mul, hfh, Pi.smul_apply', hf1,
      smul_eq_mul]
    ring
  have hrhs_ae : ((((f : HardySpace) : L2T) - fw • e0 : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ ((f : HardySpace) : L2T) t - fw := by
    filter_upwards [Lp.coeFn_sub ((f : HardySpace) : L2T) (fw • e0),
      Lp.coeFn_smul fw e0, coe_hardyBasis_zero_ae] with t hsub hsf h0
    rw [hsub, Pi.sub_apply, hsf, Pi.smul_apply, smul_eq_mul, h0, mul_one]
  have hpt_ae : ∀ᵐ t ∂μT,
      ((f : HardySpace) : L2T) t = fw + (fourier (T := 1) 1 t - (w : ℂ)) * (h : L2T) t := by
    filter_upwards [hh_ae, hlhs_ae, hrhs_ae] with t h1 h2 h3
    have h4 : (fourier (T := 1) 1 t - (w : ℂ)) * (h : L2T) t =
        ((f : HardySpace) : L2T) t - fw := by
      rw [← h2, h1, h3]
    linear_combination -h4
  have hφ0_ae : ((φ • e0 : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ θ t / (fourier (T := 1) 1 t - (w : ℂ)) := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) φ e0, hφ_ae, coe_hardyBasis_zero_ae] with t h1 h2 h0
    rw [h1, Pi.smul_apply', smul_eq_mul, h2, h0, mul_one]
  have hdecomp : φ • ((f : HardySpace) : L2T) = fw • (φ • e0) + θ • (h : L2T) := by
    apply Lp.ext
    filter_upwards [hpt_ae, hφ0_ae, hφ_ae,
      Lp.coeFn_lpSMul (r := 2) φ ((f : HardySpace) : L2T),
      Lp.coeFn_add (fw • (φ • e0)) (θ • (h : L2T)),
      Lp.coeFn_smul fw (φ • e0),
      Lp.coeFn_lpSMul (r := 2) θ (h : L2T)] with t hf_eq hφ0 hφt hφf hadd hsf0 hθh
    rw [hφf, Pi.smul_apply', smul_eq_mul, hadd, Pi.add_apply, hsf0, Pi.smul_apply, smul_eq_mul,
      hφ0, hθh, Pi.smul_apply', smul_eq_mul, hφt, hf_eq]
    have hne := hden_ne t
    field_simp [hne]
  have hθ_zero : modelL2Projection θ (θ • (h : L2T)) = 0 := by
    rw [modelL2Projection_def, ContinuousLinearMap.comp_apply,
      Submodule.orthogonalProjectionOnto_eq_zero_iff]
    have hmem : hardySubmodule.orthogonalProjectionOnto (θ • (h : L2T)) = toeplitz θ h := by
      rw [toeplitz_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Submodule.subtypeL_apply, Lp.multiplicationOperator_apply]
    rw [hmem]
    exact Submodule.le_orthogonal_orthogonal (toeplitz θ).range ⟨h, rfl⟩
  rw [← modelL2Projection_smul_eq_compressedMultiplier, hdecomp, map_add, map_smul, hθ_zero,
    add_zero, hproj0, inner_modelReproducingKernel]

private lemma exists_compressedMultiplier_eq_rankOne_apply
    {θ : LinfT} (hθ : IsInnerMultiplier θ) (w : Metric.ball (0 : ℂ) 1) :
    ∃ ψ : LinfT, ∀ f : hardyModelSpace θ,
      ⟪modelConjugation θ hθ (modelReproducingKernel θ w), f⟫_ℂ • modelReproducingKernel θ w =
        compressedMultiplier θ ψ f := by
  have hw : ‖(w : ℂ)‖ < 1 := mem_ball_zero_iff.mp w.2
  have hden_ge (t : UnitAddCircle) : 1 - ‖(w : ℂ)‖ ≤ ‖fourier (T := 1) 1 t - (w : ℂ)‖ := by
    have h1 := norm_sub_norm_le (fourier (T := 1) 1 t) (w : ℂ)
    rw [fourier_apply, Circle.norm_coe] at h1
    exact h1
  let φ_fn : UnitAddCircle → ℂ := fun t ↦ θ t / (fourier (T := 1) 1 t - (w : ℂ))
  have hφ_meas : AEStronglyMeasurable φ_fn μT :=
    ((Lp.aestronglyMeasurable θ).aemeasurable.div
      ((fourier (T := 1) 1).continuous.sub continuous_const).measurable.aemeasurable
      ).aestronglyMeasurable
  have hφ_memLp : MemLp φ_fn ∞ μT := by
    refine memLp_top_of_bound hφ_meas (1 / (1 - ‖(w : ℂ)‖)) ?_
    filter_upwards [hθ.ae_norm_eq_one] with t ht
    dsimp only [φ_fn]
    rw [norm_div, ht]
    exact div_le_div₀ zero_le_one le_rfl (by linarith) (hden_ge t)
  obtain ⟨φ, hφ_ae⟩ : ∃ φ : LinfT, (φ : UnitAddCircle → ℂ) =ᵐ[μT] φ_fn :=
    ⟨hφ_memLp.toLp φ_fn, hφ_memLp.coeFn_toLp⟩
  refine ⟨star φ, fun f ↦ ext_inner_left ℂ fun g ↦ ?_⟩
  rw [inner_smul_right, ← adjoint_compressedMultiplier, ContinuousLinearMap.adjoint_inner_right,
    compressedMultiplier_rankOneSymbol_apply hθ w φ hφ_ae g, inner_smul_left, inner_conj_symm,
    mul_comm]

private lemma mem_truncatedToeplitzSubmodule_of_eq_compressedMultiplier
    {θ : LinfT} {A : hardyModelSpace θ →L[ℂ] hardyModelSpace θ}
    (h : ∃ ψ : LinfT, ∀ f : hardyModelSpace θ, A f = compressedMultiplier θ ψ f) :
    A ∈ truncatedToeplitzSubmodule θ := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨φ, hφ⟩ := isTruncatedToeplitzOp_compressedMultiplier θ ψ
  exact ⟨φ, fun f fInf hfInf ↦ (hψ f).trans (hφ f fInf hfInf)⟩

/-- **Sarason's rank-one theorem** (Sarason 2007, Theorem 5.1): for every inner multiplier
$\theta$ and interior point $w \in \mathbb{D}$, the rank-one operator
$k_w^\theta \otimes C_\theta k_w^\theta$ is a truncated Toeplitz operator on $K_\theta$. -/
theorem rankOne_modelReproducingKernel_modelConjugation_mem_truncatedToeplitzSubmodule
    {θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hθ : IsInnerMultiplier θ)
    (w : Metric.ball (0 : ℂ) 1) :
    InnerProductSpace.rankOne ℂ (modelReproducingKernel θ w)
        (modelConjugation θ hθ (modelReproducingKernel θ w)) ∈
      truncatedToeplitzSubmodule θ :=
  mem_truncatedToeplitzSubmodule_of_eq_compressedMultiplier
    (exists_compressedMultiplier_eq_rankOne_apply hθ w)

end RankOneTTO

/-! ### $C$-Real Orthonormal Bases and Symmetric Matrix Representation -/

section CRealBasis

/-- An orthonormal basis `b` of a complex inner product space `H` is *$C$-real* with respect to a
conjugate-linear isometric equivalence `C` if $C(b_i) = b_i$ for every index $i$. -/
def IsCRealBasis {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (C : H ≃ₗᵢ⋆[ℂ] H) (b : OrthonormalBasis ι ℂ H) : Prop :=
  ∀ i : ι, C (b i) = b i

/-- Definitional expansion of `HardyModelSpace.IsCRealBasis`. -/
theorem isCRealBasis_def {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (C : H ≃ₗᵢ⋆[ℂ] H) (b : OrthonormalBasis ι ℂ H) :
    IsCRealBasis C b = (∀ i : ι, C (b i) = b i) :=
  (rfl)

/-- Pointwise characterization of `HardyModelSpace.IsCRealBasis`. -/
@[simp]
theorem isCRealBasis_iff {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (C : H ≃ₗᵢ⋆[ℂ] H) (b : OrthonormalBasis ι ℂ H) :
    IsCRealBasis C b ↔ ∀ i : ι, C (b i) = b i :=
  Iff.rfl

/-- Matrix entries of a bounded linear operator with respect to an orthonormal basis equal the
inner products $\langle b_i, T b_j \rangle$. -/
theorem toMatrix_apply_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : OrthonormalBasis ι ℂ H)
    (T : H →L[ℂ] H) (i j : ι) :
    LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap i j = ⟪b i, T (b j)⟫_ℂ := by
  rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  rfl

/-- Matrix entries of a rank-one operator `InnerProductSpace.rankOne ℂ x y` in an orthonormal
basis `b` equal $\langle b_i, x \rangle \langle y, b_j \rangle$. -/
theorem toMatrix_rankOne_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : OrthonormalBasis ι ℂ H)
    (x y : H) (i j : ι) :
    LinearMap.toMatrix b.toBasis b.toBasis (InnerProductSpace.rankOne ℂ x y).toLinearMap i j =
      ⟪b i, x⟫_ℂ * ⟪y, b j⟫_ℂ := by
  rw [toMatrix_apply_eq_inner, InnerProductSpace.rankOne_apply, inner_smul_right, mul_comm]

/-- **Garcia's matrix representation** (Garcia 2006, Lemma 2.7): a $C$-symmetric operator has a
complex symmetric matrix in every $C$-real orthonormal basis. -/
theorem isSymm_toMatrix_of_isCSymmetric_of_isCRealBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : InnerProductSpace.IsConjugation C)
    {T : H →L[ℂ] H} (hT : ContinuousLinearMap.IsCSymmetric C T)
    {b : OrthonormalBasis ι ℂ H} (hb : IsCRealBasis C b) :
    (LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, toMatrix_apply_eq_inner, toMatrix_apply_eq_inner]
  have hsymm := hC.isCSymmetric_iff_inner.mp hT (b j) (b i)
  rwa [hb j, hb i] at hsymm

end CRealBasis

end HardyModelSpace
