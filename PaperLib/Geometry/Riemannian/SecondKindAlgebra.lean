/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.RayleighTrace
public import PaperLib.Geometry.Riemannian.CurvatureDecomposition

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# Symmetric Two-Tensors and the Algebraic Curvature Operator of the Second Kind

Pointwise algebraic theory of symmetric and traceless symmetric two-tensors (`SymmTwoTensor`,
`TracelessSymmTwoTensor`) and the algebraic **curvature operator of the second kind** on
finite-dimensional real inner product spaces (`namespace LinearMap.BilinForm`), including
dimension formulas, completeness identities, trace and squared-trace formulas for Weyl-type
tensors, the Dai–Fu symmetric-action norm-sum identity, and exclusion of eigenvalue multiplicity
`(1, N - 1)`. Manifold-level and sphere-witness realizations live in
`PaperLib.Geometry.Riemannian.SecondKind`.

## Main declarations

* `LinearMap.BilinForm.SymmTwoTensor`, `LinearMap.BilinForm.TracelessSymmTwoTensor`,
  `LinearMap.BilinForm.metricTensor`, `LinearMap.BilinForm.projTraceless`,
  `LinearMap.BilinForm.symmProd`, `LinearMap.BilinForm.offDiagUnit`.
* `LinearMap.BilinForm.finrank_symmTwoTensor`, `LinearMap.BilinForm.finrank_tracelessSymmTwoTensor`,
  `LinearMap.BilinForm.finrank_tracelessSymmTwoTensor_cast`,
  `LinearMap.BilinForm.sum_orthonormalBasis_symmTwoTensor_mul`,
  `LinearMap.BilinForm.sum_orthonormalBasis_tracelessSymmTwoTensor_mul`.
* `LinearMap.BilinForm.quadToSymmOp`, `LinearMap.BilinForm.quadSecondKindOp`,
  `LinearMap.BilinForm.isSymmetric_quadSecondKindOp`,
  `LinearMap.BilinForm.trace_quadSecondKindOp_eq`,
  `LinearMap.BilinForm.quadSecondKindOp_kulkarniNomizu_innerₗ`,
  `LinearMap.BilinForm.trace_quadSecondKindOp_eq_zero`,
  `LinearMap.BilinForm.trace_comp_self_quadSecondKindOp_weyl`.
* `LinearMap.BilinForm.toEnd`, `LinearMap.BilinForm.symmActQuad`,
  `LinearMap.BilinForm.sum_quadHilbertSchmidtNormSq_symmActQuad_weyl`,
  `LinearMap.BilinForm.eq_zero_of_quadSecondKindOp_eq_smul_on_orth`,
  `LinearMap.BilinForm.eq_zero_of_quadSecondKindOp_eq_smul_on_orth_weyl`.
-/

public section

open LinearMap (BilinForm)
open LinearMap.BilinForm Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LinearMap.BilinForm

/-! ### 1. Symmetric and traceless symmetric two-tensors -/

/-- Real inner product space of symmetric bilinear forms on `W` with the Hilbert–Schmidt norm. -/
@[ext] structure SymmTwoTensor (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] where
  /-- The underlying real bilinear form. -/
  toBilinForm : BilinForm ℝ W
  /-- Symmetry of the underlying bilinear form. -/
  isSymm : toBilinForm.IsSymm

section SymmTwoTensorSec
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

namespace SymmTwoTensor
/-- Symmetry evaluation lemma for a symmetric two-tensor. -/
theorem apply_symm (A : SymmTwoTensor W) (u v : W) : A.toBilinForm u v = A.toBilinForm v u :=
  A.isSymm.eq u v
/-- Additive commutative group structure on `SymmTwoTensor W`. -/
instance instAddCommGroup : AddCommGroup (SymmTwoTensor W) where
  zero := ⟨0, ⟨fun _ _ ↦ rfl⟩⟩
  add A B := ⟨A.toBilinForm + B.toBilinForm, ⟨fun _ _ ↦ by simp [A.apply_symm, B.apply_symm]⟩⟩
  neg A := ⟨-A.toBilinForm, ⟨fun _ _ ↦ by simp [A.apply_symm]⟩⟩
  sub A B := ⟨A.toBilinForm - B.toBilinForm, ⟨fun _ _ ↦ by simp [A.apply_symm, B.apply_symm]⟩⟩
  nsmul n A := ⟨n • A.toBilinForm, ⟨fun _ _ ↦ by simp [A.apply_symm]⟩⟩
  zsmul n A := ⟨n • A.toBilinForm, ⟨fun _ _ ↦ by simp [A.apply_symm]⟩⟩
  add_assoc _ _ _ := SymmTwoTensor.ext (add_assoc _ _ _)
  zero_add _ := SymmTwoTensor.ext (zero_add _)
  add_zero _ := SymmTwoTensor.ext (add_zero _)
  add_comm _ _ := SymmTwoTensor.ext (add_comm _ _)
  neg_add_cancel _ := SymmTwoTensor.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := SymmTwoTensor.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := SymmTwoTensor.ext (zero_nsmul _)
  nsmul_succ _ _ := SymmTwoTensor.ext (succ_nsmul _ _)
  zsmul_zero' _ := SymmTwoTensor.ext (zero_zsmul _)
  zsmul_succ' n A := SymmTwoTensor.ext (show ((n.succ : ℤ) • A.toBilinForm) =
    (n : ℤ) • A.toBilinForm + A.toBilinForm by push_cast; rw [add_zsmul, one_zsmul])
  zsmul_neg' _ _ := SymmTwoTensor.ext (negSucc_zsmul _ _)
/-- Real vector space structure on `SymmTwoTensor W`. -/
instance instModule : Module ℝ (SymmTwoTensor W) where
  smul c A := ⟨c • A.toBilinForm, ⟨fun _ _ ↦ by simp [A.apply_symm]⟩⟩
  one_smul _ := SymmTwoTensor.ext (one_smul ℝ _)
  mul_smul _ _ _ := SymmTwoTensor.ext (mul_smul _ _ _)
  smul_zero _ := SymmTwoTensor.ext (smul_zero _)
  smul_add _ _ _ := SymmTwoTensor.ext (smul_add _ _ _)
  add_smul _ _ _ := SymmTwoTensor.ext (add_smul _ _ _)
  zero_smul _ := SymmTwoTensor.ext (zero_smul ℝ _)
@[simp] theorem toBilinForm_zero : (0 : SymmTwoTensor W).toBilinForm = 0 := (rfl)
@[simp] theorem toBilinForm_add (A B : SymmTwoTensor W) :
    (A + B).toBilinForm = A.toBilinForm + B.toBilinForm := (rfl)
@[simp] theorem toBilinForm_neg (A : SymmTwoTensor W) : (-A).toBilinForm = -A.toBilinForm := (rfl)
@[simp] theorem toBilinForm_sub (A B : SymmTwoTensor W) :
    (A - B).toBilinForm = A.toBilinForm - B.toBilinForm := (rfl)
@[simp] theorem toBilinForm_smul (c : ℝ) (A : SymmTwoTensor W) :
    (c • A).toBilinForm = c • A.toBilinForm := (rfl)
/-- Canonical injective linear map embedding `SymmTwoTensor W` into `BilinForm ℝ W`. -/
def toBilinFormₗ : SymmTwoTensor W →ₗ[ℝ] BilinForm ℝ W where
  toFun := toBilinForm; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem toBilinFormₗ_apply (A : SymmTwoTensor W) : toBilinFormₗ A = A.toBilinForm := (rfl)
/-- Hilbert–Schmidt inner product core on `SymmTwoTensor W`. -/
@[no_expose] instance instInnerProductSpaceCore : InnerProductSpace.Core ℝ (SymmTwoTensor W) where
  inner A B := hilbertSchmidtInner A.toBilinForm B.toBilinForm
  conj_inner_symm A B := hilbertSchmidtInner_comm B.toBilinForm A.toBilinForm
  re_inner_nonneg A := by
    simpa only [RCLike.re_to_real, ← hilbertSchmidtNormSq_def] using
      hilbertSchmidtNormSq_nonneg A.toBilinForm
  add_left A₁ A₂ B := hilbertSchmidtInner_add_left A₁.toBilinForm A₂.toBilinForm B.toBilinForm
  smul_left A B c := hilbertSchmidtInner_smul_left c A.toBilinForm B.toBilinForm
  definite A h := SymmTwoTensor.ext (hilbertSchmidtNormSq_eq_zero_iff.mp
    (by rwa [hilbertSchmidtNormSq_def]))
/-- Hilbert–Schmidt normed additive group structure on `SymmTwoTensor W`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (SymmTwoTensor W) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
/-- Hilbert–Schmidt real inner product space structure on `SymmTwoTensor W`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (SymmTwoTensor W) :=
  InnerProductSpace.ofCore _
/-- `SymmTwoTensor W` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (SymmTwoTensor W) :=
  FiniteDimensional.of_injective toBilinFormₗ fun _ _ h ↦ SymmTwoTensor.ext h
/-- Inner product on `SymmTwoTensor W` equals `hilbertSchmidtInner`. -/
theorem inner_eq_hilbertSchmidtInner (A B : SymmTwoTensor W) :
    ⟪A, B⟫_ℝ = hilbertSchmidtInner A.toBilinForm B.toBilinForm := (rfl)
/-- Orthonormal-basis formula for the inner product on `SymmTwoTensor W`. -/
theorem inner_eq_sum {ι : Type*} [Fintype ι] (A B : SymmTwoTensor W)
    (b : OrthonormalBasis ι ℝ W) :
    ⟪A, B⟫_ℝ = ∑ i, ∑ j, A.toBilinForm (b i) (b j) * B.toBilinForm (b i) (b j) :=
  hilbertSchmidtInner_eq_sum A.toBilinForm B.toBilinForm b
end SymmTwoTensor

end SymmTwoTensorSec

/-- The inner product `innerₗ W` regarded as a symmetric two-tensor on `W`. -/
def metricTensor (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] : SymmTwoTensor W := ⟨innerₗ W, isSymm_iff.mpr isSymm_inner⟩

section MetricTensorProps
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

@[simp] theorem metricTensor_toBilinForm : (metricTensor W).toBilinForm = innerₗ W := (rfl)
@[simp] theorem inner_metricTensor_right (A : SymmTwoTensor W) :
    ⟪A, metricTensor W⟫_ℝ = TauCeti.bilinFormTrace A.toBilinForm :=
  hilbertSchmidtInner_innerₗ_right A.toBilinForm
@[simp] theorem inner_metricTensor_left (A : SymmTwoTensor W) :
    ⟪metricTensor W, A⟫_ℝ = TauCeti.bilinFormTrace A.toBilinForm :=
  hilbertSchmidtInner_innerₗ_left A.toBilinForm

end MetricTensorProps

/-- Real inner product space of traceless symmetric bilinear forms on `W`. -/
@[ext] structure TracelessSymmTwoTensor (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] where
  /-- The underlying real bilinear form. -/
  toBilinForm : BilinForm ℝ W
  /-- Symmetry of the underlying bilinear form. -/
  isSymm : toBilinForm.IsSymm
  /-- Vanishing metric trace of the underlying bilinear form. -/
  trace_eq_zero : TauCeti.bilinFormTrace toBilinForm = 0

section SymmAndTraceless
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

namespace TracelessSymmTwoTensor
/-- Symmetry evaluation lemma for a traceless symmetric two-tensor. -/
theorem apply_symm (A : TracelessSymmTwoTensor W) (u v : W) :
    A.toBilinForm u v = A.toBilinForm v u := A.isSymm.eq u v
/-- Additive commutative group structure on `TracelessSymmTwoTensor W`. -/
instance instAddCommGroup : AddCommGroup (TracelessSymmTwoTensor W) where
  zero := ⟨0, ⟨fun _ _ ↦ rfl⟩, map_zero TauCeti.bilinFormTrace⟩
  add A B := ⟨A.toBilinForm + B.toBilinForm, ⟨fun _ _ ↦ by simp [A.apply_symm, B.apply_symm]⟩,
    by rw [map_add, A.trace_eq_zero, B.trace_eq_zero, add_zero]⟩
  neg A := ⟨-A.toBilinForm, ⟨fun _ _ ↦ by simp [A.apply_symm]⟩,
    by rw [map_neg, A.trace_eq_zero, neg_zero]⟩
  sub A B := ⟨A.toBilinForm - B.toBilinForm, ⟨fun _ _ ↦ by simp [A.apply_symm, B.apply_symm]⟩,
    by rw [map_sub, A.trace_eq_zero, B.trace_eq_zero, sub_zero]⟩
  nsmul n A := ⟨n • A.toBilinForm, ⟨fun _ _ ↦ by simp [A.apply_symm]⟩,
    by rw [map_nsmul, A.trace_eq_zero, smul_zero]⟩
  zsmul n A := ⟨n • A.toBilinForm, ⟨fun _ _ ↦ by simp [A.apply_symm]⟩,
    by rw [map_zsmul, A.trace_eq_zero, smul_zero]⟩
  add_assoc _ _ _ := TracelessSymmTwoTensor.ext (add_assoc _ _ _)
  zero_add _ := TracelessSymmTwoTensor.ext (zero_add _)
  add_zero _ := TracelessSymmTwoTensor.ext (add_zero _)
  add_comm _ _ := TracelessSymmTwoTensor.ext (add_comm _ _)
  neg_add_cancel _ := TracelessSymmTwoTensor.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := TracelessSymmTwoTensor.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := TracelessSymmTwoTensor.ext (zero_nsmul _)
  nsmul_succ _ _ := TracelessSymmTwoTensor.ext (succ_nsmul _ _)
  zsmul_zero' _ := TracelessSymmTwoTensor.ext (zero_zsmul _)
  zsmul_succ' n A := TracelessSymmTwoTensor.ext (show ((n.succ : ℤ) • A.toBilinForm) =
    (n : ℤ) • A.toBilinForm + A.toBilinForm by push_cast; rw [add_zsmul, one_zsmul])
  zsmul_neg' _ _ := TracelessSymmTwoTensor.ext (negSucc_zsmul _ _)
/-- Real vector space structure on `TracelessSymmTwoTensor W`. -/
instance instModule : Module ℝ (TracelessSymmTwoTensor W) where
  smul c A := ⟨c • A.toBilinForm, ⟨fun _ _ ↦ by simp [A.apply_symm]⟩,
    by rw [map_smul, A.trace_eq_zero, smul_zero]⟩
  one_smul _ := TracelessSymmTwoTensor.ext (one_smul ℝ _)
  mul_smul _ _ _ := TracelessSymmTwoTensor.ext (mul_smul _ _ _)
  smul_zero _ := TracelessSymmTwoTensor.ext (smul_zero _)
  smul_add _ _ _ := TracelessSymmTwoTensor.ext (smul_add _ _ _)
  add_smul _ _ _ := TracelessSymmTwoTensor.ext (add_smul _ _ _)
  zero_smul _ := TracelessSymmTwoTensor.ext (zero_smul ℝ _)
@[simp] theorem toBilinForm_zero : (0 : TracelessSymmTwoTensor W).toBilinForm = 0 := (rfl)
@[simp] theorem toBilinForm_add (A B : TracelessSymmTwoTensor W) :
    (A + B).toBilinForm = A.toBilinForm + B.toBilinForm := (rfl)
@[simp] theorem toBilinForm_neg (A : TracelessSymmTwoTensor W) :
    (-A).toBilinForm = -A.toBilinForm := (rfl)
@[simp] theorem toBilinForm_sub (A B : TracelessSymmTwoTensor W) :
    (A - B).toBilinForm = A.toBilinForm - B.toBilinForm := (rfl)
@[simp] theorem toBilinForm_smul (c : ℝ) (A : TracelessSymmTwoTensor W) :
    (c • A).toBilinForm = c • A.toBilinForm := (rfl)
/-- Hilbert–Schmidt inner product core on `TracelessSymmTwoTensor W`. -/
@[no_expose] instance instInnerProductSpaceCore :
    InnerProductSpace.Core ℝ (TracelessSymmTwoTensor W) where
  inner A B := hilbertSchmidtInner A.toBilinForm B.toBilinForm
  conj_inner_symm A B := hilbertSchmidtInner_comm B.toBilinForm A.toBilinForm
  re_inner_nonneg A := by
    simpa only [RCLike.re_to_real, ← hilbertSchmidtNormSq_def] using
      hilbertSchmidtNormSq_nonneg A.toBilinForm
  add_left A₁ A₂ B := hilbertSchmidtInner_add_left A₁.toBilinForm A₂.toBilinForm B.toBilinForm
  smul_left A B c := hilbertSchmidtInner_smul_left c A.toBilinForm B.toBilinForm
  definite A h := TracelessSymmTwoTensor.ext (hilbertSchmidtNormSq_eq_zero_iff.mp
    (by rwa [hilbertSchmidtNormSq_def]))
/-- Hilbert–Schmidt normed additive group structure on `TracelessSymmTwoTensor W`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (TracelessSymmTwoTensor W) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
/-- Hilbert–Schmidt real inner product space structure on `TracelessSymmTwoTensor W`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (TracelessSymmTwoTensor W) :=
  InnerProductSpace.ofCore _
/-- Canonical linear isometry `TracelessSymmTwoTensor W →ₗᵢ[ℝ] SymmTwoTensor W`. -/
def toSymmTwoTensor : TracelessSymmTwoTensor W →ₗᵢ[ℝ] SymmTwoTensor W where
  toFun S := ⟨S.toBilinForm, S.isSymm⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' _ := by rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; rfl
@[simp] theorem toSymmTwoTensor_toBilinForm (S : TracelessSymmTwoTensor W) :
    (toSymmTwoTensor S).toBilinForm = S.toBilinForm := (rfl)
/-- `TracelessSymmTwoTensor W` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (TracelessSymmTwoTensor W) :=
  FiniteDimensional.of_injective toSymmTwoTensor.toLinearMap toSymmTwoTensor.injective
/-- Inner product on `TracelessSymmTwoTensor W` equals `hilbertSchmidtInner`. -/
theorem inner_eq_hilbertSchmidtInner (A B : TracelessSymmTwoTensor W) :
    ⟪A, B⟫_ℝ = hilbertSchmidtInner A.toBilinForm B.toBilinForm := (rfl)
/-- Orthonormal-basis formula for the inner product on `TracelessSymmTwoTensor W`. -/
theorem inner_eq_sum {ι : Type*} [Fintype ι] (A B : TracelessSymmTwoTensor W)
    (b : OrthonormalBasis ι ℝ W) :
    ⟪A, B⟫_ℝ = ∑ i, ∑ j, A.toBilinForm (b i) (b j) * B.toBilinForm (b i) (b j) :=
  hilbertSchmidtInner_eq_sum A.toBilinForm B.toBilinForm b
end TracelessSymmTwoTensor

/-- Orthogonal projection `h ↦ h - (tr h / dim W) • g` onto traceless symmetric two-tensors. -/
def projTraceless : SymmTwoTensor W →ₗ[ℝ] TracelessSymmTwoTensor W where
  toFun h :=
    ⟨h.toBilinForm - (TauCeti.bilinFormTrace h.toBilinForm / (Module.finrank ℝ W : ℝ)) • innerₗ W,
      ⟨fun u v ↦ by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul]
        rw [h.apply_symm u v, real_inner_comm u v]⟩,
      by
        rw [map_sub, map_smul, TauCeti.bilinFormTrace_inner, smul_eq_mul]
        rcases Nat.eq_zero_or_pos (Module.finrank ℝ W) with hn | hn
        · have htr0 : TauCeti.bilinFormTrace h.toBilinForm = 0 := by
            rw [TauCeti.bilinFormTrace_eq_sum h.toBilinForm (stdOrthonormalBasis ℝ W)]
            exact Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
          simp [htr0, hn]
        · have hn' : (Module.finrank ℝ W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp; ring⟩
  map_add' _ _ := by
    ext u v; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      TracelessSymmTwoTensor.toBilinForm_add, SymmTwoTensor.toBilinForm_add, smul_eq_mul]; ring
  map_smul' _ _ := by
    ext u v; simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply,
      TracelessSymmTwoTensor.toBilinForm_smul, SymmTwoTensor.toBilinForm_smul, smul_eq_mul]; ring
/-- Underlying bilinear form of `projTraceless h`. -/
theorem projTraceless_toBilinForm (h : SymmTwoTensor W) : (projTraceless h).toBilinForm =
    h.toBilinForm -
      (TauCeti.bilinFormTrace h.toBilinForm / (Module.finrank ℝ W : ℝ)) • innerₗ W := (rfl)
@[simp] theorem projTraceless_apply (h : SymmTwoTensor W) (u v : W) :
    (projTraceless h).toBilinForm u v = h.toBilinForm u v -
      (TauCeti.bilinFormTrace h.toBilinForm / (Module.finrank ℝ W : ℝ)) * ⟪u, v⟫_ℝ := (rfl)
/-- Adjointness `⟪projTraceless h, S⟫ = ⟪h, S.toSymmTwoTensor⟫`. -/
theorem inner_projTraceless_eq (h : SymmTwoTensor W) (S : TracelessSymmTwoTensor W) :
    ⟪projTraceless h, S⟫_ℝ = ⟪h, TracelessSymmTwoTensor.toSymmTwoTensor S⟫_ℝ := by
  rw [TracelessSymmTwoTensor.inner_eq_hilbertSchmidtInner, projTraceless_toBilinForm,
    SymmTwoTensor.inner_eq_hilbertSchmidtInner, TracelessSymmTwoTensor.toSymmTwoTensor_toBilinForm,
    sub_eq_add_neg, hilbertSchmidtInner_add_left, ← neg_smul, hilbertSchmidtInner_smul_left,
    hilbertSchmidtInner_innerₗ_left, S.trace_eq_zero, mul_zero, add_zero]
@[simp] theorem projTraceless_toSymmTwoTensor (S : TracelessSymmTwoTensor W) :
    projTraceless (TracelessSymmTwoTensor.toSymmTwoTensor S) = S := by
  ext u v; simp [S.trace_eq_zero]
/-- Inner product of two projected symmetric two-tensors. -/
theorem inner_projTraceless_projTraceless (h₁ h₂ : SymmTwoTensor W) :
    ⟪projTraceless h₁, projTraceless h₂⟫_ℝ = ⟪h₁, h₂⟫_ℝ -
      TauCeti.bilinFormTrace h₁.toBilinForm * TauCeti.bilinFormTrace h₂.toBilinForm /
        (Module.finrank ℝ W : ℝ) := by
  rw [inner_projTraceless_eq, SymmTwoTensor.inner_eq_hilbertSchmidtInner,
    TracelessSymmTwoTensor.toSymmTwoTensor_toBilinForm, projTraceless_toBilinForm,
    sub_eq_add_neg, hilbertSchmidtInner_add_right, ← neg_smul, hilbertSchmidtInner_smul_right,
    hilbertSchmidtInner_innerₗ_right, ← SymmTwoTensor.inner_eq_hilbertSchmidtInner]; ring
end SymmAndTraceless

/-! ### 2. Symmetric products, off-diagonal units, dimensions, and completeness -/

section SymmProdAndDimensions
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Symmetric product `(u ⊙ v)(a, b) = ⟪u, a⟫ ⟪v, b⟫ + ⟪v, a⟫ ⟪u, b⟫`. -/
def symmProd (u v : W) : SymmTwoTensor W :=
  ⟨LinearMap.mk₂ ℝ (fun a b ↦ ⟪u, a⟫_ℝ * ⟪v, b⟫_ℝ + ⟪v, a⟫_ℝ * ⟪u, b⟫_ℝ)
      (fun _ _ _ ↦ by simp only [inner_add_right]; ring)
      (fun _ _ _ ↦ by simp only [real_inner_smul_right]; ring)
      (fun _ _ _ ↦ by simp only [inner_add_right]; ring)
      (fun _ _ _ ↦ by simp only [real_inner_smul_right]; ring),
    ⟨fun _ _ ↦ by simp only [LinearMap.mk₂_apply]; ring⟩⟩
@[simp] theorem symmProd_toBilinForm_apply (u v a b : W) :
    (symmProd u v).toBilinForm a b = ⟪u, a⟫_ℝ * ⟪v, b⟫_ℝ + ⟪v, a⟫_ℝ * ⟪u, b⟫_ℝ := (rfl)
/-- Commutativity of `symmProd`. -/
theorem symmProd_comm (u v : W) : symmProd u v = symmProd v u := by
  ext a b; simp only [symmProd_toBilinForm_apply]; ring
/-- Metric trace of `symmProd u v` equals `2 ⟪u, v⟫`. -/
@[simp] theorem bilinFormTrace_symmProd (u v : W) :
    TauCeti.bilinFormTrace (symmProd u v).toBilinForm = 2 * ⟪u, v⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ W; rw [TauCeti.bilinFormTrace_eq_sum _ b]
  have h1 : ∑ i, ⟪u, b i⟫_ℝ * ⟪v, b i⟫_ℝ = ⟪u, v⟫_ℝ := by
    simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner u v
  have h2 : ∑ i, ⟪v, b i⟫_ℝ * ⟪u, b i⟫_ℝ = ⟪u, v⟫_ℝ := by
    rw [real_inner_comm]; simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner v u
  simp only [symmProd_toBilinForm_apply, Finset.sum_add_distrib, h1, h2]; ring
/-- Pairing a symmetric two-tensor `h` with `symmProd u v` gives `2 h(u, v)`. -/
@[simp] theorem inner_symmProd_right (h : SymmTwoTensor W) (u v : W) :
    ⟪h, symmProd u v⟫_ℝ = 2 * h.toBilinForm u v := by
  let b := stdOrthonormalBasis ℝ W; rw [SymmTwoTensor.inner_eq_sum h (symmProd u v) b]
  have heval (x y : W) :
      ∑ i, ∑ j, h.toBilinForm (b i) (b j) * (⟪x, b i⟫_ℝ * ⟪y, b j⟫_ℝ) = h.toBilinForm x y := by
    conv_rhs => rw [← b.sum_repr' x, ← b.sum_repr' y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_comm x (b j), real_inner_comm y (b i)]; ring)
  simp only [symmProd_toBilinForm_apply, mul_add, Finset.sum_add_distrib, heval, h.apply_symm v u]
  ring
@[simp] theorem inner_symmProd_left (u v : W) (h : SymmTwoTensor W) :
    ⟪symmProd u v, h⟫_ℝ = 2 * h.toBilinForm u v := by rw [real_inner_comm, inner_symmProd_right]
/-- Inner product of two symmetric products. -/
theorem inner_symmProd_symmProd (u v w z : W) :
    ⟪symmProd u v, symmProd w z⟫_ℝ = 2 * (⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ + ⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ) := by
  rw [inner_symmProd_left, symmProd_toBilinForm_apply, real_inner_comm w u, real_inner_comm z v,
    real_inner_comm z u, real_inner_comm w v]
/-- Pairing `projTraceless ((1 / 2) • symmProd u v)` with `S` evaluates `S` on `(u, v)`. -/
theorem inner_projTraceless_half_symmProd (u v : W) (S : TracelessSymmTwoTensor W) :
    ⟪projTraceless ((1 / 2 : ℝ) • symmProd u v), S⟫_ℝ = S.toBilinForm u v := by
  rw [inner_projTraceless_eq, real_inner_smul_left, inner_symmProd_left,
    TracelessSymmTwoTensor.toSymmTwoTensor_toBilinForm]; ring

/-- Unit off-diagonal traceless symmetric two-tensor `(1 / √2) (eᵢ ⊙ eⱼ)` for `i ≠ j`. -/
def offDiagUnit {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ W) {i j : ι} (hij : i ≠ j) :
    TracelessSymmTwoTensor W :=
  ⟨((1 / Real.sqrt 2 : ℝ) • symmProd (e i) (e j)).toBilinForm,
    ((1 / Real.sqrt 2 : ℝ) • symmProd (e i) (e j)).isSymm,
    by rw [SymmTwoTensor.toBilinForm_smul, map_smul, bilinFormTrace_symmProd,
      e.orthonormal.2 hij, mul_zero, smul_zero]⟩
@[simp] theorem offDiagUnit_toBilinForm_apply {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ W) {i j : ι} (hij : i ≠ j) (u v : W) :
    (offDiagUnit e hij).toBilinForm u v =
      (1 / Real.sqrt 2) * (⟪e i, u⟫_ℝ * ⟪e j, v⟫_ℝ + ⟪e j, u⟫_ℝ * ⟪e i, v⟫_ℝ) := (rfl)
/-- Swapping the two indices leaves `offDiagUnit` unchanged. -/
theorem offDiagUnit_swap {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ W)
    {i j : ι} (hij : i ≠ j) : offDiagUnit e hij = offDiagUnit e hij.symm := by
  ext u v; simp only [offDiagUnit_toBilinForm_apply]; ring
/-- Pairing a traceless symmetric two-tensor `S` with `offDiagUnit e hij` gives `√2 S(eᵢ, eⱼ)`. -/
theorem inner_offDiagUnit_right {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ W)
    {i j : ι} (hij : i ≠ j) (S : TracelessSymmTwoTensor W) :
    ⟪S, offDiagUnit e hij⟫_ℝ = Real.sqrt 2 * S.toBilinForm (e i) (e j) := by
  have h1 : ⟪S, offDiagUnit e hij⟫_ℝ =
      ⟪TracelessSymmTwoTensor.toSymmTwoTensor S, (1 / Real.sqrt 2 : ℝ) • symmProd (e i) (e j)⟫_ℝ :=
    rfl
  rw [h1, real_inner_smul_right, inner_symmProd_right,
    TracelessSymmTwoTensor.toSymmTwoTensor_toBilinForm]
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp; rw [Real.sq_sqrt (by norm_num)]
/-- Self-inner product of `offDiagUnit e hij` equals `1`. -/
theorem inner_offDiagUnit_self {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ W)
    {i j : ι} (hij : i ≠ j) : ⟪offDiagUnit e hij, offDiagUnit e hij⟫_ℝ = 1 := by
  have h1 (k : ι) : ⟪e k, e k⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow]
  rw [inner_offDiagUnit_right, offDiagUnit_toBilinForm_apply, h1 i, h1 j,
    e.orthonormal.2 hij.symm, e.orthonormal.2 hij]
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num); field_simp; ring
@[simp] theorem norm_offDiagUnit {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ W)
    {i j : ι} (hij : i ≠ j) : ‖offDiagUnit e hij‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_offDiagUnit_self, Real.sqrt_one]
/-- Off-diagonal unit tensors for distinct unordered pairs are orthogonal. -/
theorem inner_offDiagUnit_eq_zero {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ W)
    {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (h1 : ¬(i = k ∧ j = l)) (h2 : ¬(i = l ∧ j = k)) :
    ⟪offDiagUnit e hij, offDiagUnit e hkl⟫_ℝ = 0 := by
  classical
  rw [inner_offDiagUnit_right, offDiagUnit_toBilinForm_apply,
    orthonormal_iff_ite.mp e.orthonormal i k, orthonormal_iff_ite.mp e.orthonormal j l,
    orthonormal_iff_ite.mp e.orthonormal j k, orthonormal_iff_ite.mp e.orthonormal i l]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> by_cases hjk : j = k <;> by_cases hil : i = l
  all_goals simp_all

private lemma two_mul_card_le_pairs (n : ℕ) :
    2 * Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    let e : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} ≃
        {p : Fin n × Fin n // p.1 ≤ p.2} ⊕ Fin (n + 1) :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
          if hj : (j : ℕ) < n then Sum.inl ⟨(⟨i, lt_of_le_of_lt hij hj⟩, ⟨j, hj⟩), hij⟩
          else Sum.inr i
        invFun := fun | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(i.castSucc, j.castSucc), hij⟩
                      | Sum.inr i => ⟨(i, Fin.last n), Fin.le_last i⟩
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          by_cases hj : (j : ℕ) < n
          · simp [hj]
          · have hjeq : j = Fin.last n := Fin.ext (by
              have := j.isLt; simp only [Fin.val_last]; omega)
            simp [hjeq]
        right_inv := fun | Sum.inl p => by simp [p.1.2.isLt] | Sum.inr _ => by simp }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin, mul_add, ih]; ring

/-- Twice the real dimension of `SymmTwoTensor W` equals `n (n + 1)`. -/
theorem two_mul_finrank_symmTwoTensor :
    2 * Module.finrank ℝ (SymmTwoTensor W) = Module.finrank ℝ W * (Module.finrank ℝ W + 1) := by
  classical
  let e := stdOrthonormalBasis ℝ W
  let P := {p : Fin (Module.finrank ℝ W) × Fin (Module.finrank ℝ W) // p.1 ≤ p.2}
  let v : P → SymmTwoTensor W := fun p ↦ if p.1.1 = p.1.2 then
    (1 / 2 : ℝ) • symmProd (e p.1.1) (e p.1.1)
    else (1 / Real.sqrt 2 : ℝ) • symmProd (e p.1.1) (e p.1.2)
  have he1 (k : Fin (Module.finrank ℝ W)) : ⟪e k, e k⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow]
  have hv : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun p q ↦ by
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, v]
      by_cases h1 : p.1.1 = p.1.2
      · simp only [h1, ↓reduceIte, real_inner_smul_left, real_inner_smul_right,
          inner_symmProd_symmProd]; rw [he1 p.1.2]; norm_num
      · simp only [h1, ↓reduceIte, real_inner_smul_left, real_inner_smul_right,
          inner_symmProd_symmProd]
        rw [he1 p.1.1, he1 p.1.2, e.orthonormal.2 h1, e.orthonormal.2 (Ne.symm h1)]
        have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
        field_simp; rw [Real.sq_sqrt (by norm_num)]; ring
    · simp only [hpq, ↓reduceIte, v]
      have hne1 : ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) := fun ⟨h1, h2⟩ ↦
        hpq (Subtype.ext (Prod.ext h1 h2))
      have hne2 : ¬(p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) := fun ⟨h1, h2⟩ ↦ by
        have heq1 : p.1.1 = q.1.1 := le_antisymm (p.2.trans (by rw [h2])) (q.2.trans (by rw [← h1]))
        exact hpq (Subtype.ext (Prod.ext heq1 (by rw [h2, ← heq1, h1])))
      have hprod : ⟪symmProd (e p.1.1) (e p.1.2), symmProd (e q.1.1) (e q.1.2)⟫_ℝ = 0 := by
        rw [inner_symmProd_symmProd, orthonormal_iff_ite.mp e.orthonormal,
          orthonormal_iff_ite.mp e.orthonormal, orthonormal_iff_ite.mp e.orthonormal,
          orthonormal_iff_ite.mp e.orthonormal]
        by_cases a : p.1.1 = q.1.1 <;> by_cases b : p.1.2 = q.1.2 <;>
          by_cases c : p.1.1 = q.1.2 <;> by_cases d : p.1.2 = q.1.1
        all_goals simp_all
      split_ifs with hp hq hq
      · rw [← hp, ← hq] at hprod; rw [real_inner_smul_left, real_inner_smul_right, hprod]; ring
      · rw [← hp] at hprod; rw [real_inner_smul_left, real_inner_smul_right, hprod]; ring
      · rw [← hq] at hprod; rw [real_inner_smul_left, real_inner_smul_right, hprod]; ring
      · rw [real_inner_smul_left, real_inner_smul_right, hprod]; ring
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [top_le_iff, ← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro h hh; rw [Submodule.mem_bot]
    have hle : ∀ i j, i ≤ j → h.toBilinForm (e i) (e j) = 0 := fun i j hij ↦ by
      have horth : ⟪v ⟨(i, j), hij⟩, h⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal _ h).mp hh _ (Submodule.subset_span ⟨⟨(i, j), hij⟩, rfl⟩)
      simp only [v] at horth
      split_ifs at horth with heq
      · subst heq; rw [real_inner_smul_left, inner_symmProd_left] at horth; linarith
      · rw [real_inner_smul_left, inner_symmProd_left] at horth
        have hpos : (1 / Real.sqrt 2) * 2 ≠ 0 := by positivity
        exact (mul_eq_zero.mp (show ((1 / Real.sqrt 2) * 2) * h.toBilinForm (e i) (e j) = 0 by
          linarith)).resolve_left hpos
    exact inner_self_eq_zero.mp (by
      rw [SymmTwoTensor.inner_eq_sum h h e]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rcases le_total i j with hij | hji
      · rw [hle i j hij, mul_zero]
      · rw [h.apply_symm, hle j i hji, mul_zero])
  rw [Module.finrank_eq_card_basis (OrthonormalBasis.mk hv hsp).toBasis, two_mul_card_le_pairs]
/-- The real dimension of `SymmTwoTensor W` equals `n (n + 1) / 2`. -/
theorem finrank_symmTwoTensor :
    Module.finrank ℝ (SymmTwoTensor W) = Module.finrank ℝ W * (Module.finrank ℝ W + 1) / 2 := by
  have h := two_mul_finrank_symmTwoTensor (W := W); omega
/-- Twice the real dimension of `TracelessSymmTwoTensor W` equals `(n - 1) (n + 2)` (`1 ≤ n`). -/
theorem two_mul_finrank_tracelessSymmTwoTensor (hn : 1 ≤ Module.finrank ℝ W) :
    2 * Module.finrank ℝ (TracelessSymmTwoTensor W) =
      (Module.finrank ℝ W - 1) * (Module.finrank ℝ W + 2) := by
  let trMap : SymmTwoTensor W →ₗ[ℝ] ℝ := TauCeti.bilinFormTrace.comp SymmTwoTensor.toBilinFormₗ
  have hker : TracelessSymmTwoTensor W ≃ₗ[ℝ] LinearMap.ker trMap :=
    { toFun := fun S ↦ ⟨TracelessSymmTwoTensor.toSymmTwoTensor S, by
        simpa [trMap, LinearMap.mem_ker] using S.trace_eq_zero⟩
      invFun := fun x ↦ ⟨x.1.toBilinForm, x.1.isSymm, LinearMap.mem_ker.mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ Subtype.ext (map_add TracelessSymmTwoTensor.toSymmTwoTensor _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul TracelessSymmTwoTensor.toSymmTwoTensor _ _) }
  have hsurj : LinearMap.range trMap = ⊤ := by
    rw [eq_top_iff]; intro r _
    refine ⟨(r / (Module.finrank ℝ W : ℝ)) • metricTensor W, ?_⟩
    simp only [trMap, LinearMap.comp_apply, SymmTwoTensor.toBilinFormₗ_apply,
      metricTensor_toBilinForm, map_smul, TauCeti.bilinFormTrace_inner, smul_eq_mul]
    exact div_mul_cancel₀ r (Nat.cast_ne_zero.mpr (by omega))
  have hrn := LinearMap.finrank_range_add_finrank_ker trMap
  rw [hsurj, finrank_top, Module.finrank_self, ← hker.finrank_eq] at hrn
  have hsym := two_mul_finrank_symmTwoTensor (W := W)
  have hnat : (Module.finrank ℝ W - 1) * (Module.finrank ℝ W + 2) + 2 =
      Module.finrank ℝ W * (Module.finrank ℝ W + 1) := by
    cases h : Module.finrank ℝ W with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; ring
  omega
/-- The real dimension of `TracelessSymmTwoTensor W` equals `(n - 1) (n + 2) / 2`. -/
theorem finrank_tracelessSymmTwoTensor :
    Module.finrank ℝ (TracelessSymmTwoTensor W) =
      (Module.finrank ℝ W - 1) * (Module.finrank ℝ W + 2) / 2 := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ W) with hn | hn
  · have hsym : Module.finrank ℝ (SymmTwoTensor W) = 0 := by rw [finrank_symmTwoTensor, hn]
    have hle : Module.finrank ℝ (TracelessSymmTwoTensor W) ≤ Module.finrank ℝ (SymmTwoTensor W) :=
      LinearMap.finrank_le_finrank_of_injective
        (f := TracelessSymmTwoTensor.toSymmTwoTensor.toLinearMap)
        TracelessSymmTwoTensor.toSymmTwoTensor.injective
    rw [hn]; omega
  · have h := two_mul_finrank_tracelessSymmTwoTensor (W := W) hn; omega
/-- Real-cast dimension formula `dim (TracelessSymmTwoTensor W) = (n - 1) (n + 2) / 2` (`1 ≤ n`). -/
theorem finrank_tracelessSymmTwoTensor_cast (hn : 1 ≤ Module.finrank ℝ W) :
    (Module.finrank ℝ (TracelessSymmTwoTensor W) : ℝ) =
      ((Module.finrank ℝ W : ℝ) - 1) * ((Module.finrank ℝ W : ℝ) + 2) / 2 := by
  have hnat := two_mul_finrank_tracelessSymmTwoTensor (W := W) hn
  have h1 : ((Module.finrank ℝ W - 1 : ℕ) : ℝ) = (Module.finrank ℝ W : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hcast := congrArg (Nat.cast (R := ℝ)) hnat; push_cast at hcast; rw [h1] at hcast; linarith

/-- Completeness identity on `SymmTwoTensor W`. -/
theorem sum_orthonormalBasis_symmTwoTensor_mul {ι μ : Type*} [Fintype ι] [Fintype μ]
    [DecidableEq ι] (E : OrthonormalBasis μ ℝ (SymmTwoTensor W)) (e : OrthonormalBasis ι ℝ W)
    (a b c d : ι) :
    ∑ m, (E m).toBilinForm (e a) (e b) * (E m).toBilinForm (e c) (e d) =
      (1 / 2 : ℝ) * ((if a = c then (1 : ℝ) else 0) * (if b = d then 1 else 0) +
        (if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0)) := by
  let X : SymmTwoTensor W := (1 / 2 : ℝ) • symmProd (e a) (e b)
  let Y : SymmTwoTensor W := (1 / 2 : ℝ) • symmProd (e c) (e d)
  have hsum := E.sum_inner_mul_inner X Y
  have hX (m : μ) : ⟪X, E m⟫_ℝ = (E m).toBilinForm (e a) (e b) := by
    simp only [X, real_inner_smul_left, inner_symmProd_left]; ring
  have hY (m : μ) : ⟪E m, Y⟫_ℝ = (E m).toBilinForm (e c) (e d) := by
    simp only [Y, real_inner_smul_right, inner_symmProd_right]; ring
  simp only [hX, hY] at hsum; rw [hsum]
  simp only [X, Y, real_inner_smul_left, real_inner_smul_right, inner_symmProd_symmProd,
    orthonormal_iff_ite.mp e.orthonormal]; ring

/-- **Completeness identity on `TracelessSymmTwoTensor W`**: for any orthonormal bases `S`, `e`,
`∑ m, (S m)(eₐ, e_b) (S m)(e_c, e_d) = (1/2)(δ_{ac}δ_{bd} + δ_{ad}δ_{bc}) - (1/n)δ_{ab}δ_{cd}`. -/
theorem sum_orthonormalBasis_tracelessSymmTwoTensor_mul {ι μ : Type*} [Fintype ι] [Fintype μ]
    [DecidableEq ι] (S : OrthonormalBasis μ ℝ (TracelessSymmTwoTensor W))
    (e : OrthonormalBasis ι ℝ W) (a b c d : ι) :
    ∑ m, (S m).toBilinForm (e a) (e b) * (S m).toBilinForm (e c) (e d) =
      (1 / 2 : ℝ) * ((if a = c then (1 : ℝ) else 0) * (if b = d then 1 else 0) +
        (if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0)) -
      (1 / (Module.finrank ℝ W : ℝ)) *
        (if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) := by
  let X := projTraceless ((1 / 2 : ℝ) • symmProd (e a) (e b))
  let Y := projTraceless ((1 / 2 : ℝ) • symmProd (e c) (e d))
  have hsum := S.sum_inner_mul_inner X Y
  have hX (m : μ) : ⟪X, S m⟫_ℝ = (S m).toBilinForm (e a) (e b) :=
    inner_projTraceless_half_symmProd (e a) (e b) (S m)
  have hY (m : μ) : ⟪S m, Y⟫_ℝ = (S m).toBilinForm (e c) (e d) := by
    rw [real_inner_comm]; exact inner_projTraceless_half_symmProd (e c) (e d) (S m)
  simp only [hX, hY] at hsum; rw [hsum, inner_projTraceless_projTraceless]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_symmProd_symmProd,
    SymmTwoTensor.toBilinForm_smul, map_smul, bilinFormTrace_symmProd, smul_eq_mul,
    orthonormal_iff_ite.mp e.orthonormal]; ring
end SymmProdAndDimensions

/-! ### 3. Algebraic curvature operator of the second kind -/

section QuadSecondKind
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
local notation "QuadForm" => W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ

private lemma sum_pull_m_4 {ι μ : Type*} [Fintype ι] [Fintype μ] (f : μ → ι → ι → ι → ι → ℝ) :
    ∑ m, ∑ i, ∑ j, ∑ k, ∑ l, f m i j k l = ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, f m i j k l := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
private lemma sum4_swap_pairs {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
private lemma sum_contract_first_last_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (T : QuadForm)
    (b : OrthonormalBasis ι ℝ W) (c : OrthonormalBasis κ ℝ W) (u v : W) :
    ∑ k, T (b k) u v (b k) = ∑ l, T (c l) u v (c l) := by
  let B : BilinForm ℝ W := LinearMap.mk₂ ℝ (fun x y ↦ T x u v y)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  change ∑ k, B (b k) (b k) = ∑ l, B (c l) (c l)
  rw [← TauCeti.bilinFormTrace_eq_sum B b, TauCeti.bilinFormTrace_eq_sum B c]
private def quadSliceBilin (T : QuadForm) (u v : W) : BilinForm ℝ W :=
  LinearMap.mk₂ ℝ (fun x y ↦ T u x v y)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Algebraic curvature action `φ ↦ ((u, v) ↦ ∑ k l, T(u, e_k, v, e_l) φ(e_k, e_l))` on
symmetric two-tensors. -/
def quadToSymmOp (T : QuadForm) (hswap : ∀ u v w z, T u v w z = T w z u v) :
    SymmTwoTensor W →ₗ[ℝ] SymmTwoTensor W where
  toFun φ :=
    ⟨LinearMap.mk₂ ℝ (fun u v ↦ ∑ k, ∑ l,
          T u (stdOrthonormalBasis ℝ W k) v (stdOrthonormalBasis ℝ W l) *
            φ.toBilinForm (stdOrthonormalBasis ℝ W k) (stdOrthonormalBasis ℝ W l))
        (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
        (fun _ _ _ ↦ by simp [mul_assoc, ← Finset.mul_sum])
        (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
        (fun _ _ _ ↦ by simp [mul_assoc, ← Finset.mul_sum]),
      ⟨fun u v ↦ by
        simp only [LinearMap.mk₂_apply]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [hswap v _ u _, φ.apply_symm]⟩⟩
  map_add' _ _ := by ext u v; simp [LinearMap.mk₂_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext u v; simp only [LinearMap.mk₂_apply, SymmTwoTensor.toBilinForm_smul, LinearMap.smul_apply,
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Basis-independent orthonormal-basis formula for `quadToSymmOp`. -/
theorem quadToSymmOp_apply_eq_sum {ι : Type*} [Fintype ι] (T : QuadForm)
    (hswap : ∀ u v w z, T u v w z = T w z u v) (φ : SymmTwoTensor W)
    (b : OrthonormalBasis ι ℝ W) (u v : W) :
    (quadToSymmOp T hswap φ).toBilinForm u v =
      ∑ k, ∑ l, T u (b k) v (b l) * φ.toBilinForm (b k) (b l) := by
  have h := hilbertSchmidtInner_eq_sum (quadSliceBilin T u v) φ.toBilinForm b
  rw [hilbertSchmidtInner_def] at h; exact h
/-- Orthonormal-basis formula for `⟪quadToSymmOp T hswap A, B⟫`. -/
theorem inner_quadToSymmOp_eq_sum {ι : Type*} [Fintype ι] (T : QuadForm)
    (hswap : ∀ u v w z, T u v w z = T w z u v) (A B : SymmTwoTensor W)
    (b : OrthonormalBasis ι ℝ W) :
    ⟪quadToSymmOp T hswap A, B⟫_ℝ = ∑ i, ∑ j, ∑ k, ∑ l,
      T (b i) (b k) (b j) (b l) * A.toBilinForm (b k) (b l) * B.toBilinForm (b i) (b j) := by
  rw [SymmTwoTensor.inner_eq_sum _ _ b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [quadToSymmOp_apply_eq_sum T hswap A b (b i) (b j), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
/-- Symmetry of `quadToSymmOp` for quadrilinear forms antisymmetric in both pairs. -/
theorem isSymmetric_quadToSymmOp (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v) : (quadToSymmOp T hswap).IsSymmetric := by
  let b := stdOrthonormalBasis ℝ W; intro A B
  rw [inner_quadToSymmOp_eq_sum T hswap A B b, real_inner_comm,
    inner_quadToSymmOp_eq_sum T hswap B A b, sum4_swap_pairs]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [h₁ (b i) (b k), h₂ (b k) (b i), neg_neg]; ring

/-- Algebraic curvature operator of the second kind `projTraceless ∘ₗ quadToSymmOp T ∘ₗ ι`. -/
def quadSecondKindOp (T : QuadForm) (hswap : ∀ u v w z, T u v w z = T w z u v) :
    TracelessSymmTwoTensor W →ₗ[ℝ] TracelessSymmTwoTensor W :=
  projTraceless ∘ₗ quadToSymmOp T hswap ∘ₗ TracelessSymmTwoTensor.toSymmTwoTensor.toLinearMap
/-- Definitional unfolding of `quadSecondKindOp`. -/
theorem quadSecondKindOp_def (T : QuadForm) (hswap : ∀ u v w z, T u v w z = T w z u v) :
    quadSecondKindOp T hswap = projTraceless ∘ₗ quadToSymmOp T hswap ∘ₗ
      TracelessSymmTwoTensor.toSymmTwoTensor.toLinearMap := (rfl)
/-- Symmetry of `quadSecondKindOp`. -/
theorem isSymmetric_quadSecondKindOp (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v) : (quadSecondKindOp T hswap).IsSymmetric := by
  intro A B
  simp only [quadSecondKindOp_def, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
    inner_projTraceless_eq]
  rw [isSymmetric_quadToSymmOp T h₁ h₂ hswap, real_inner_comm, ← inner_projTraceless_eq,
    real_inner_comm]
/-- Orthonormal-basis formula for `⟪quadSecondKindOp T hswap A, B⟫`. -/
theorem inner_quadSecondKindOp_eq_sum {ι : Type*} [Fintype ι] (T : QuadForm)
    (hswap : ∀ u v w z, T u v w z = T w z u v) (A B : TracelessSymmTwoTensor W)
    (b : OrthonormalBasis ι ℝ W) :
    ⟪quadSecondKindOp T hswap A, B⟫_ℝ = ∑ i, ∑ j, ∑ k, ∑ l,
      T (b i) (b k) (b j) (b l) * A.toBilinForm (b k) (b l) * B.toBilinForm (b i) (b j) := by
  simp only [quadSecondKindOp_def, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
    inner_projTraceless_eq, inner_quadToSymmOp_eq_sum T hswap _ _ b,
    TracelessSymmTwoTensor.toSymmTwoTensor_toBilinForm]

/-- Diagonal evaluation on an off-diagonal unit tensor:
`⟪quadSecondKindOp T (offDiagUnit e hij), offDiagUnit e hij⟫ = T(eᵢ, eⱼ, eⱼ, eᵢ)`. -/
theorem inner_quadSecondKindOp_offDiagUnit {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (e : OrthonormalBasis ι ℝ W) {i j : ι} (hij : i ≠ j) :
    ⟪quadSecondKindOp T hswap (offDiagUnit e hij), offDiagUnit e hij⟫_ℝ =
      T (e i) (e j) (e j) (e i) := by
  classical
  rw [inner_quadSecondKindOp_eq_sum T hswap _ _ e]
  have hdiag (u v w : W) : T u u v w = 0 := by linarith [h₁ u u v w]
  have hval (a b : ι) : (offDiagUnit e hij).toBilinForm (e a) (e b) =
      (1 / Real.sqrt 2) * ((if i = a then 1 else 0) * (if j = b then 1 else 0) +
        (if j = a then 1 else 0) * (if i = b then 1 else 0)) := by
    simp only [offDiagUnit_toBilinForm_apply, orthonormal_iff_ite.mp e.orthonormal]
  simp_rw [hval]
  have hkl (a b : ι) :
      ∑ k, ∑ l, T (e a) (e k) (e b) (e l) * ((1 / Real.sqrt 2) *
          ((if i = k then 1 else 0) * (if j = l then 1 else 0) +
            (if j = k then 1 else 0) * (if i = l then 1 else 0))) =
        (1 / Real.sqrt 2) * (T (e a) (e i) (e b) (e j) + T (e a) (e j) (e b) (e i)) := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  have hfact (a b : ι) :
      ∑ k, ∑ l, T (e a) (e k) (e b) (e l) * ((1 / Real.sqrt 2) *
            ((if i = k then 1 else 0) * (if j = l then 1 else 0) +
              (if j = k then 1 else 0) * (if i = l then 1 else 0))) *
          ((1 / Real.sqrt 2) * ((if i = a then 1 else 0) * (if j = b then 1 else 0) +
            (if j = a then 1 else 0) * (if i = b then 1 else 0))) =
        (1 / Real.sqrt 2) * (T (e a) (e i) (e b) (e j) + T (e a) (e j) (e b) (e i)) *
          ((1 / Real.sqrt 2) * ((if i = a then 1 else 0) * (if j = b then 1 else 0) +
            (if j = a then 1 else 0) * (if i = b then 1 else 0))) := by
    rw [← hkl a b, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  simp_rw [hfact]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hdiag]
  have hji : T (e j) (e i) (e i) (e j) = T (e i) (e j) (e j) (e i) := by
    rw [h₁ (e j) (e i), h₂ (e i) (e j), neg_neg]
  rw [hji]; have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp; rw [Real.sq_sqrt (by norm_num)]; ring

omit [FiniteDimensional ℝ W] in
private lemma sum4_symm_contraction {ι : Type*} [Fintype ι] [DecidableEq ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (b : OrthonormalBasis ι ℝ W) :
    ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b k) (b j) (b l) * ((1 / 2 : ℝ) *
      ((if k = i then (1 : ℝ) else 0) * (if l = j then 1 else 0) +
        (if k = j then (1 : ℝ) else 0) * (if l = i then 1 else 0))) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, T (b i) (b j) (b j) (b i) := by
  have hdiag (u v w : W) : T u u v w = 0 := by linarith [h₁ u u v w]
  have hkl (i j : ι) :
      ∑ k, ∑ l, T (b i) (b k) (b j) (b l) * ((1 / 2 : ℝ) *
        ((if k = i then (1 : ℝ) else 0) * (if l = j then 1 else 0) +
          (if k = j then (1 : ℝ) else 0) * (if l = i then 1 else 0))) =
      (1 / 2 : ℝ) * T (b i) (b j) (b j) (b i) := by
    have hk (k : ι) :
        ∑ l, T (b i) (b k) (b j) (b l) * ((1 / 2 : ℝ) *
          ((if k = i then (1 : ℝ) else 0) * (if l = j then 1 else 0) +
            (if k = j then (1 : ℝ) else 0) * (if l = i then 1 else 0))) =
        (if k = i then (1 / 2 : ℝ) * T (b i) (b k) (b j) (b j) else 0) +
        (if k = j then (1 / 2 : ℝ) * T (b i) (b k) (b j) (b i) else 0) := by
      have hl (l : ι) : T (b i) (b k) (b j) (b l) * ((1 / 2 : ℝ) *
          ((if k = i then (1 : ℝ) else 0) * (if l = j then 1 else 0) +
            (if k = j then (1 : ℝ) else 0) * (if l = i then 1 else 0))) =
          (if l = j then (if k = i then (1 / 2 : ℝ) * T (b i) (b k) (b j) (b l) else 0) else 0) +
          (if l = i then (if k = j then (1 / 2 : ℝ) * T (b i) (b k) (b j) (b l) else 0)
            else 0) := by split_ifs <;> ring
      simp only [hl, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [hk, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hdiag, mul_zero, zero_add]
  simp only [hkl, ← Finset.mul_sum]

/-- Trace of `quadToSymmOp T hswap` equals `(1 / 2) ∑ i j, T(bᵢ, bⱼ, bⱼ, bᵢ)`. -/
theorem trace_quadToSymmOp_eq {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (hswap : ∀ u v w z, T u v w z = T w z u v)
    (b : OrthonormalBasis ι ℝ W) :
    LinearMap.trace ℝ (SymmTwoTensor W) (quadToSymmOp T hswap) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, T (b i) (b j) (b j) (b i) := by
  classical
  let E := stdOrthonormalBasis ℝ (SymmTwoTensor W); rw [LinearMap.trace_eq_sum_inner _ E]
  have hterm (m : _) : ⟪E m, quadToSymmOp T hswap (E m)⟫_ℝ =
      ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b k) (b j) (b l) *
        ((E m).toBilinForm (b k) (b l) * (E m).toBilinForm (b i) (b j)) := by
    rw [real_inner_comm, inner_quadToSymmOp_eq_sum T hswap _ _ b]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  simp_rw [hterm]; rw [sum_pull_m_4]
  simp_rw [← Finset.mul_sum, sum_orthonormalBasis_symmTwoTensor_mul E b]
  exact sum4_symm_contraction T h₁ b

/-- Trace of `quadSecondKindOp T hswap` equals `((n + 2) / (2 n)) ∑ i j, T(bᵢ, bⱼ, bⱼ, bᵢ)`
whenever `1 ≤ n = dim W`. -/
theorem trace_quadSecondKindOp_eq {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hn : 1 ≤ Module.finrank ℝ W) (b : OrthonormalBasis ι ℝ W) :
    LinearMap.trace ℝ (TracelessSymmTwoTensor W) (quadSecondKindOp T hswap) =
      (((Module.finrank ℝ W : ℝ) + 2) / (2 * (Module.finrank ℝ W : ℝ))) *
        ∑ i, ∑ j, T (b i) (b j) (b j) (b i) := by
  classical
  let S := stdOrthonormalBasis ℝ (TracelessSymmTwoTensor W); rw [LinearMap.trace_eq_sum_inner _ S]
  have hterm (m : _) : ⟪S m, quadSecondKindOp T hswap (S m)⟫_ℝ =
      ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b k) (b j) (b l) *
        ((S m).toBilinForm (b k) (b l) * (S m).toBilinForm (b i) (b j)) := by
    rw [real_inner_comm, inner_quadSecondKindOp_eq_sum T hswap _ _ b]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  simp_rw [hterm]; rw [sum_pull_m_4]
  simp_rw [← Finset.mul_sum, sum_orthonormalBasis_tracelessSymmTwoTensor_mul S b, mul_sub,
    Finset.sum_sub_distrib]
  have h2 : ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b k) (b j) (b l) *
        ((1 / (Module.finrank ℝ W : ℝ)) * (if k = l then (1 : ℝ) else 0) *
          (if i = j then 1 else 0)) =
      -(1 / (Module.finrank ℝ W : ℝ)) * ∑ i, ∑ k, T (b i) (b k) (b k) (b i) := by
    have hij (i j : ι) :
        ∑ k, ∑ l, T (b i) (b k) (b j) (b l) * ((1 / (Module.finrank ℝ W : ℝ)) *
          (if k = l then (1 : ℝ) else 0) * (if i = j then 1 else 0)) =
        if i = j then (1 / (Module.finrank ℝ W : ℝ)) * ∑ k, T (b i) (b k) (b j) (b k) else 0 := by
      split_ifs with h
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hl (l : ι) : T (b i) (b k) (b j) (b l) * ((1 / (Module.finrank ℝ W : ℝ)) *
            (if k = l then (1 : ℝ) else 0) * 1) =
            if k = l then (1 / (Module.finrank ℝ W : ℝ)) * T (b i) (b k) (b j) (b l) else 0 := by
          split_ifs <;> ring
        simp only [hl, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp
    simp only [hij, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
    rw [neg_mul, ← mul_neg]; congr 1; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ h₂ (b i) (b k) (b i) (b k)
  rw [sum4_symm_contraction T h₁ b, h2]
  have hn' : (Module.finrank ℝ W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; ring

/-- The algebraic curvature operator of the second kind of `g ⊙ g` equals `2 • id`. -/
theorem quadSecondKindOp_kulkarniNomizu_innerₗ :
    quadSecondKindOp (kulkarniNomizu (innerₗ W) (innerₗ W))
      ((isSymm_iff.mpr isSymm_inner).kulkarniNomizu_swap_pairs (isSymm_iff.mpr isSymm_inner)) =
      (2 : ℝ) • LinearMap.id := by
  let b := stdOrthonormalBasis ℝ W; ext1 S; ext u v
  simp only [quadSecondKindOp_def, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
    LinearMap.smul_apply, LinearMap.id_apply]
  have hQ (x y : W) :
      (quadToSymmOp (kulkarniNomizu (innerₗ W) (innerₗ W))
        ((isSymm_iff.mpr isSymm_inner).kulkarniNomizu_swap_pairs (isSymm_iff.mpr isSymm_inner))
        (TracelessSymmTwoTensor.toSymmTwoTensor S)).toBilinForm x y = 2 * S.toBilinForm x y := by
    rw [quadToSymmOp_apply_eq_sum _ _ _ b]
    have h1 : ∑ k, ∑ l, ⟪x, b l⟫_ℝ * ⟪b k, y⟫_ℝ * S.toBilinForm (b k) (b l) =
        S.toBilinForm y x := by
      conv_rhs => rw [← b.sum_repr' y, ← b.sum_repr' x]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [real_inner_comm x (b k)]; ring)
    have h2 : ∑ k, ∑ l, ⟪x, y⟫_ℝ * ⟪b k, b l⟫_ℝ * S.toBilinForm (b k) (b l) = 0 := by
      classical
      have hk (k : _) : ∑ l, ⟪x, y⟫_ℝ * ⟪b k, b l⟫_ℝ * S.toBilinForm (b k) (b l) =
          ⟪x, y⟫_ℝ * S.toBilinForm (b k) (b k) := by
        have hl (l : _) : ⟪x, y⟫_ℝ * ⟪b k, b l⟫_ℝ * S.toBilinForm (b k) (b l) =
            if k = l then ⟪x, y⟫_ℝ * S.toBilinForm (b k) (b l) else 0 := by
          rw [orthonormal_iff_ite.mp b.orthonormal]; split_ifs <;> ring
        simp only [hl, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      simp only [hk, ← Finset.mul_sum, ← TauCeti.bilinFormTrace_eq_sum S.toBilinForm b,
        S.trace_eq_zero, mul_zero]
    have hsplit (k l : Fin (Module.finrank ℝ W)) :
        kulkarniNomizu (innerₗ W) (innerₗ W) x (b k) y (b l) * S.toBilinForm (b k) (b l) =
          2 * (⟪x, b l⟫_ℝ * ⟪b k, y⟫_ℝ * S.toBilinForm (b k) (b l)) -
          2 * (⟪x, y⟫_ℝ * ⟪b k, b l⟫_ℝ * S.toBilinForm (b k) (b l)) := by
      simp only [kulkarniNomizu_apply, innerₗ_apply_apply]; ring
    simp only [TracelessSymmTwoTensor.toSymmTwoTensor_toBilinForm, hsplit, Finset.sum_sub_distrib,
      ← Finset.mul_sum, h1, h2, S.apply_symm y x]; ring
  have htr : TauCeti.bilinFormTrace (quadToSymmOp (kulkarniNomizu (innerₗ W) (innerₗ W))
      ((isSymm_iff.mpr isSymm_inner).kulkarniNomizu_swap_pairs (isSymm_iff.mpr isSymm_inner))
      (TracelessSymmTwoTensor.toSymmTwoTensor S)).toBilinForm = 0 := by
    rw [TauCeti.bilinFormTrace_eq_sum _ b]
    simp_rw [hQ, ← Finset.mul_sum, ← TauCeti.bilinFormTrace_eq_sum S.toBilinForm b,
      S.trace_eq_zero, mul_zero]
  rw [projTraceless_apply, hQ, htr, zero_div, zero_mul, sub_zero,
    TracelessSymmTwoTensor.toBilinForm_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul]

/-- Additivity of `quadSecondKindOp` in the quadrilinear form. -/
theorem quadSecondKindOp_add (S T : QuadForm)
    (hS : ∀ u v w z, S u v w z = S w z u v) (hT : ∀ u v w z, T u v w z = T w z u v) :
    quadSecondKindOp (S + T) (fun u v w z ↦ by simp [hS u v w z, hT u v w z]) =
      quadSecondKindOp S hS + quadSecondKindOp T hT := by
  let b := stdOrthonormalBasis ℝ W; ext1 φ
  have hQ : quadToSymmOp (S + T) (fun u v w z ↦ by simp [hS u v w z, hT u v w z])
        (TracelessSymmTwoTensor.toSymmTwoTensor φ) =
      quadToSymmOp S hS (TracelessSymmTwoTensor.toSymmTwoTensor φ) +
      quadToSymmOp T hT (TracelessSymmTwoTensor.toSymmTwoTensor φ) := by
    ext u v; simp only [SymmTwoTensor.toBilinForm_add, quadToSymmOp_apply_eq_sum _ _ _ b,
      LinearMap.add_apply, add_mul, Finset.sum_add_distrib]
  simp only [quadSecondKindOp_def, LinearMap.comp_apply, LinearMap.add_apply,
    LinearIsometry.coe_toLinearMap, hQ, map_add]
/-- Scalar homogeneity of `quadSecondKindOp` in the quadrilinear form. -/
theorem quadSecondKindOp_smul (c : ℝ) (T : QuadForm) (hT : ∀ u v w z, T u v w z = T w z u v) :
    quadSecondKindOp (c • T) (fun u v w z ↦ by simp [hT u v w z]) =
      c • quadSecondKindOp T hT := by
  let b := stdOrthonormalBasis ℝ W; ext1 φ
  have hQ : quadToSymmOp (c • T) (fun u v w z ↦ by simp [hT u v w z])
        (TracelessSymmTwoTensor.toSymmTwoTensor φ) =
      c • quadToSymmOp T hT (TracelessSymmTwoTensor.toSymmTwoTensor φ) := by
    ext u v; simp only [SymmTwoTensor.toBilinForm_smul, quadToSymmOp_apply_eq_sum _ _ _ b,
      LinearMap.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  simp only [quadSecondKindOp_def, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearIsometry.coe_toLinearMap, hQ, map_smul]
/-- Congruence of `quadSecondKindOp` under equality of quadrilinear forms. -/
theorem quadSecondKindOp_congr {S T : QuadForm} (h : S = T)
    (hS : ∀ u v w z, S u v w z = S w z u v) (hT : ∀ u v w z, T u v w z = T w z u v) :
    quadSecondKindOp S hS = quadSecondKindOp T hT := by subst h; rfl

/-! ### 4. Trace-free Weyl-type tensors, symmetric action, and multiplicity exclusion -/

/-- A trace-free quadrilinear form annihilates `metricTensor W` under `quadToSymmOp`. -/
theorem quadToSymmOp_innerₗ_eq_zero_of_trace_free {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (hswap : ∀ u v w z, T u v w z = T w z u v)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0) :
    quadToSymmOp T hswap (metricTensor W) = 0 := by
  classical
  ext u v
  rw [quadToSymmOp_apply_eq_sum T hswap _ b u v, metricTensor_toBilinForm,
    SymmTwoTensor.toBilinForm_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  simp only [innerₗ_apply_apply, orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hflip : ∑ k, T u (b k) v (b k) = -∑ k, T (b k) u v (b k) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ h₁ u (b k) v (b k)
  rw [hflip, htr u v, neg_zero]
/-- For a trace-free quadrilinear form, `quadToSymmOp T hswap φ` is always traceless. -/
theorem bilinFormTrace_quadToSymmOp_eq_zero_of_trace_free {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0)
    (φ : SymmTwoTensor W) : TauCeti.bilinFormTrace (quadToSymmOp T hswap φ).toBilinForm = 0 := by
  rw [← inner_metricTensor_right, isSymmetric_quadToSymmOp T h₁ h₂ hswap,
    quadToSymmOp_innerₗ_eq_zero_of_trace_free T h₁ hswap htr, inner_zero_right]
/-- For a trace-free quadrilinear form, `quadSecondKindOp` agrees with `quadToSymmOp`. -/
theorem quadSecondKindOp_toSymmTwoTensor_eq_of_trace_free {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0)
    (φ : TracelessSymmTwoTensor W) :
    TracelessSymmTwoTensor.toSymmTwoTensor (quadSecondKindOp T hswap φ) =
      quadToSymmOp T hswap (TracelessSymmTwoTensor.toSymmTwoTensor φ) := by
  ext u v
  simp only [TracelessSymmTwoTensor.toSymmTwoTensor_toBilinForm, quadSecondKindOp_def,
    LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, projTraceless_apply,
    bilinFormTrace_quadToSymmOp_eq_zero_of_trace_free T h₁ h₂ hswap htr, zero_div, zero_mul,
    sub_zero]
/-- A trace-free algebraic curvature tensor has trace-free curvature operator of the second kind. -/
theorem trace_quadSecondKindOp_eq_zero {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0) :
    LinearMap.trace ℝ (TracelessSymmTwoTensor W) (quadSecondKindOp T hswap) = 0 := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ W) with hn | hn
  · have hdim : Module.finrank ℝ (TracelessSymmTwoTensor W) = 0 := by
      rw [finrank_tracelessSymmTwoTensor, hn]
    rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ _)]
    exact Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
  · rw [trace_quadSecondKindOp_eq T h₁ h₂ hswap hn b]
    have hsum : ∑ i, ∑ j, T (b i) (b j) (b j) (b i) = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun j _ ↦ htr (b j) (b j)
    rw [hsum, mul_zero]

private theorem sum4_ikjl_sq_eq_quadNormSq {ι : Type*} [Fintype ι] (T : QuadForm)
    (b : OrthonormalBasis ι ℝ W) :
    ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b k) (b j) (b l) * T (b i) (b k) (b j) (b l) =
      quadHilbertSchmidtNormSq T := by
  rw [quadHilbertSchmidtNormSq_eq_sum T b]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ (sq _).symm)

private theorem sum_bianchi_identities {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0) (b : OrthonormalBasis ι ℝ W) :
    (∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b k) (b j) (b l) * T (b i) (b l) (b j) (b k) =
      (1 / 2 : ℝ) * quadHilbertSchmidtNormSq T) ∧
    (∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b k) (b j) (b l) * T (b j) (b i) (b k) (b l) =
      -(1 / 2 : ℝ) * quadHilbertSchmidtNormSq T) := by
  set A := ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b k) (b j) (b l) * T (b i) (b l) (b j) (b k)
  have h2 : ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b k) (b j) (b l) * T (b k) (b j) (b i) (b l) = -A := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by
      rw [hswap (b i) (b l) (b j) (b k), h₁ (b j) (b k) (b i) (b l), mul_neg, neg_neg]
  have h3 : ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b k) (b j) (b l) * T (b j) (b i) (b k) (b l) = -A := by
    have hjl :
        ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b k) (b j) (b l) * T (b j) (b i) (b k) (b l) =
        ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b k) (b l) (b j) * T (b l) (b i) (b k) (b j) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
        ((Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm)
    rw [hjl, ← h2]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [h₂ (b i) (b k) (b l) (b j), hswap (b l) (b i) (b k) (b j),
          h₂ (b k) (b j) (b l) (b i), neg_mul_neg]
  have hzero : ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b k) (b j) (b l) *
      (T (b i) (b k) (b j) (b l) + T (b k) (b j) (b i) (b l) + T (b j) (b i) (b k) (b l)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ by rw [hcyc, mul_zero]
  simp only [mul_add, Finset.sum_add_distrib] at hzero
  rw [sum4_ikjl_sq_eq_quadNormSq T b, h2, h3] at hzero
  exact ⟨by linarith, by rw [h3]; linarith⟩

/-- For any trace-free Weyl-type quadrilinear form `T`,
`tr (quadSecondKindOp T ∘ₗ quadSecondKindOp T) = (3 / 4) ‖T‖_HS²`. -/
theorem trace_comp_self_quadSecondKindOp_weyl {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0) :
    LinearMap.trace ℝ (TracelessSymmTwoTensor W)
        (quadSecondKindOp T hswap ∘ₗ quadSecondKindOp T hswap) =
      (3 / 4 : ℝ) * quadHilbertSchmidtNormSq T := by
  classical
  let S := stdOrthonormalBasis ℝ (TracelessSymmTwoTensor W); rw [LinearMap.trace_eq_sum_inner _ S]
  have htr' (u v : W) : ∑ k, T u (b k) v (b k) = 0 := by
    have hf : ∑ k, T u (b k) v (b k) = -∑ k, T (b k) u v (b k) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ h₁ u (b k) v (b k)
    rw [hf, htr u v, neg_zero]
  have hterm (m : _) :
      ⟪S m, (quadSecondKindOp T hswap ∘ₗ quadSecondKindOp T hswap) (S m)⟫_ℝ =
        ∑ i, ∑ j, (∑ k, ∑ l, T (b i) (b k) (b j) (b l) * (S m).toBilinForm (b k) (b l)) *
          (∑ p, ∑ q, T (b i) (b p) (b j) (b q) * (S m).toBilinForm (b p) (b q)) := by
    rw [LinearMap.comp_apply, ← isSymmetric_quadSecondKindOp T h₁ h₂ hswap,
      TracelessSymmTwoTensor.inner_eq_sum _ _ b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hq := congrArg (fun X ↦ X.toBilinForm (b i) (b j))
      (quadSecondKindOp_toSymmTwoTensor_eq_of_trace_free T h₁ h₂ hswap htr (S m))
    rw [TracelessSymmTwoTensor.toSymmTwoTensor_toBilinForm,
      quadToSymmOp_apply_eq_sum T hswap _ b (b i) (b j)] at hq
    simp only [TracelessSymmTwoTensor.toSymmTwoTensor_toBilinForm] at hq; rw [hq]
  simp_rw [hterm]; rw [Finset.sum_comm]
  have hinner (i : ι) :
      ∑ m, ∑ j, (∑ k, ∑ l, T (b i) (b k) (b j) (b l) * (S m).toBilinForm (b k) (b l)) *
        (∑ p, ∑ q, T (b i) (b p) (b j) (b q) * (S m).toBilinForm (b p) (b q)) =
      ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, T (b i) (b k) (b j) (b l) * T (b i) (b p) (b j) (b q) *
        ∑ m, (S m).toBilinForm (b k) (b l) * (S m).toBilinForm (b p) (b q) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm (m : _) :
        (∑ k, ∑ l, T (b i) (b k) (b j) (b l) * (S m).toBilinForm (b k) (b l)) *
        (∑ p, ∑ q, T (b i) (b p) (b j) (b q) * (S m).toBilinForm (b p) (b q)) =
        ∑ k, ∑ l, ∑ p, ∑ q, T (b i) (b k) (b j) (b l) * T (b i) (b p) (b j) (b q) *
          ((S m).toBilinForm (b k) (b l) * (S m).toBilinForm (b p) (b q)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hm, sum_pull_m_4, ← Finset.mul_sum]
  simp_rw [hinner, sum_orthonormalBasis_tracelessSymmTwoTensor_mul S b, mul_sub,
    Finset.sum_sub_distrib]
  have htrTerm : ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b i) (b k) (b j) (b l) * T (b i) (b p) (b j) (b q) *
        ((1 / (Module.finrank ℝ W : ℝ)) * (if k = l then (1 : ℝ) else 0) *
          (if p = q then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    have hp (p : ι) : ∑ q, T (b i) (b k) (b j) (b l) * T (b i) (b p) (b j) (b q) *
        ((1 / (Module.finrank ℝ W : ℝ)) * (if k = l then (1 : ℝ) else 0) *
          (if p = q then 1 else 0)) =
        T (b i) (b k) (b j) (b l) * (1 / (Module.finrank ℝ W : ℝ)) *
          (if k = l then (1 : ℝ) else 0) * T (b i) (b p) (b j) (b p) := by
      have hq (q : ι) : T (b i) (b k) (b j) (b l) * T (b i) (b p) (b j) (b q) *
          ((1 / (Module.finrank ℝ W : ℝ)) * (if k = l then (1 : ℝ) else 0) *
            (if p = q then 1 else 0)) =
          if p = q then T (b i) (b k) (b j) (b l) * (1 / (Module.finrank ℝ W : ℝ)) *
            (if k = l then (1 : ℝ) else 0) * T (b i) (b p) (b j) (b q) else 0 := by
        split_ifs <;> ring
      simp only [hq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [hp, ← Finset.mul_sum, htr' (b i) (b j), mul_zero]
  rw [htrTerm, sub_zero]
  have hsym (i j k l : ι) :
      ∑ p, ∑ q, T (b i) (b k) (b j) (b l) * T (b i) (b p) (b j) (b q) *
        ((1 / 2 : ℝ) * ((if k = p then (1 : ℝ) else 0) * (if l = q then 1 else 0) +
          (if k = q then (1 : ℝ) else 0) * (if l = p then 1 else 0))) =
      (1 / 2 : ℝ) * (T (b i) (b k) (b j) (b l) * T (b i) (b k) (b j) (b l)) +
      (1 / 2 : ℝ) * (T (b i) (b k) (b j) (b l) * T (b i) (b l) (b j) (b k)) := by
    have hp (p : ι) :
        ∑ q, T (b i) (b k) (b j) (b l) * T (b i) (b p) (b j) (b q) *
          ((1 / 2 : ℝ) * ((if k = p then (1 : ℝ) else 0) * (if l = q then 1 else 0) +
            (if k = q then (1 : ℝ) else 0) * (if l = p then 1 else 0))) =
        (if k = p then (1 / 2 : ℝ) * (T (b i) (b k) (b j) (b l) * T (b i) (b p) (b j) (b l))
          else 0) +
        (if l = p then (1 / 2 : ℝ) * (T (b i) (b k) (b j) (b l) * T (b i) (b p) (b j) (b k))
          else 0) := by
      have hq (q : ι) : T (b i) (b k) (b j) (b l) * T (b i) (b p) (b j) (b q) *
          ((1 / 2 : ℝ) * ((if k = p then (1 : ℝ) else 0) * (if l = q then 1 else 0) +
            (if k = q then (1 : ℝ) else 0) * (if l = p then 1 else 0))) =
          (if l = q then (if k = p then
              (1 / 2 : ℝ) * (T (b i) (b k) (b j) (b l) * T (b i) (b p) (b j) (b q)) else 0)
            else 0) +
          (if k = q then (if l = p then
              (1 / 2 : ℝ) * (T (b i) (b k) (b j) (b l) * T (b i) (b p) (b j) (b q)) else 0)
            else 0) := by split_ifs <;> ring
      simp only [hq, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [hp, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [hsym, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum4_ikjl_sq_eq_quadNormSq T b, (sum_bianchi_identities T h₁ h₂ hswap hcyc b).1]; ring

/-- Metric-raised endomorphism `toEnd S : W →ₗ[ℝ] W` characterized by `⟪toEnd S u, v⟫ = S u v`. -/
def toEnd (S : BilinForm ℝ W) : W →ₗ[ℝ] W :=
  (InnerProductSpace.toDual ℝ W).symm.toLinearEquiv.toLinearMap ∘ₗ
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ S)
@[simp] theorem inner_toEnd_apply (S : BilinForm ℝ W) (u v : W) : ⟪toEnd S u, v⟫_ℝ = S u v := by
  simp [toEnd, InnerProductSpace.toDual_symm_apply]
/-- A symmetric bilinear form raises to a symmetric endomorphism. -/
theorem isSymmetric_toEnd {S : BilinForm ℝ W} (hS : S.IsSymm) : (toEnd S).IsSymmetric :=
  fun _ _ ↦ by rw [inner_toEnd_apply, real_inner_comm, inner_toEnd_apply, hS.eq]
/-- Orthonormal-basis expansion of `toEnd S u`. -/
theorem toEnd_apply_eq_sum {ι : Type*} [Fintype ι] (S : BilinForm ℝ W)
    (b : OrthonormalBasis ι ℝ W) (u : W) : toEnd S u = ∑ p, S u (b p) • b p := by
  conv_lhs => rw [← b.sum_repr' (toEnd S u)]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_comm, inner_toEnd_apply]

/-- Symmetric derivation action of a bilinear form `S` on a quadrilinear form `T`. -/
def symmActQuad (S : BilinForm ℝ W) (T : QuadForm) : QuadForm :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ LinearMap.mk₂ ℝ
      (fun w z ↦ T (toEnd S u) v w z + T u (toEnd S v) w z +
        T u v (toEnd S w) z + T u v w (toEnd S z))
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [map_add]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul]; ring))
    (fun _ _ _ ↦ by ext; simp only [map_add, LinearMap.mk₂_apply, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by
      ext; simp only [map_smul, LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by ext; simp only [map_add, LinearMap.mk₂_apply, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by
      ext; simp only [map_smul, LinearMap.mk₂_apply, LinearMap.smul_apply, smul_eq_mul]; ring)
@[simp] theorem symmActQuad_apply (S : BilinForm ℝ W) (T : QuadForm) (u v w z : W) :
    symmActQuad S T u v w z =
      T (toEnd S u) v w z + T u (toEnd S v) w z +
        T u v (toEnd S w) z + T u v w (toEnd S z) := (rfl)

private lemma sum_mul_symm_action_eq {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι]
    (S : OrthonormalBasis μ ℝ (TracelessSymmTwoTensor W)) (b : OrthonormalBasis ι ℝ W)
    (a₁ a₂ : ι) (F G : ι → ℝ) :
    ∑ m, (∑ p, (S m).toBilinForm (b a₁) (b p) * F p) *
         (∑ q, (S m).toBilinForm (b a₂) (b q) * G q) =
      (1 / 2 : ℝ) * ((if a₁ = a₂ then (1 : ℝ) else 0) * ∑ p, F p * G p + F a₂ * G a₁) -
      (1 / (Module.finrank ℝ W : ℝ)) * F a₁ * G a₂ := by
  have hm (m : μ) :
      (∑ p, (S m).toBilinForm (b a₁) (b p) * F p) * (∑ q, (S m).toBilinForm (b a₂) (b q) * G q) =
      ∑ p, ∑ q, (F p * G q) * ((S m).toBilinForm (b a₁) (b p) *
        (S m).toBilinForm (b a₂) (b q)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hm]; rw [Finset.sum_comm]
  have h2 : ∑ p, ∑ m, ∑ q, (F p * G q) *
        ((S m).toBilinForm (b a₁) (b p) * (S m).toBilinForm (b a₂) (b q)) =
      ∑ p, ∑ q, (F p * G q) *
        ∑ m, (S m).toBilinForm (b a₁) (b p) * (S m).toBilinForm (b a₂) (b q) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm)
  rw [h2]; simp_rw [sum_orthonormalBasis_tracelessSymmTwoTensor_mul S b]
  have hp (p : ι) :
      ∑ q, F p * G q * ((1 / 2 : ℝ) * ((if a₁ = a₂ then (1 : ℝ) else 0) *
          (if p = q then 1 else 0) + (if a₁ = q then (1 : ℝ) else 0) * (if p = a₂ then 1 else 0)) -
        (1 / (Module.finrank ℝ W : ℝ)) * (if a₁ = p then (1 : ℝ) else 0) *
          (if a₂ = q then 1 else 0)) =
      (1 / 2 : ℝ) * (if a₁ = a₂ then (1 : ℝ) else 0) * (F p * G p) +
      (if p = a₂ then (1 / 2 : ℝ) * (F p * G a₁) else 0) -
      (if a₁ = p then (1 / (Module.finrank ℝ W : ℝ)) * (F p * G a₂) else 0) := by
    have hq (q : ι) : F p * G q * ((1 / 2 : ℝ) * ((if a₁ = a₂ then (1 : ℝ) else 0) *
          (if p = q then 1 else 0) + (if a₁ = q then (1 : ℝ) else 0) * (if p = a₂ then 1 else 0)) -
        (1 / (Module.finrank ℝ W : ℝ)) * (if a₁ = p then (1 : ℝ) else 0) *
          (if a₂ = q then 1 else 0)) =
        (if p = q then (1 / 2 : ℝ) * (if a₁ = a₂ then (1 : ℝ) else 0) * (F p * G q) else 0) +
        (if a₁ = q then (if p = a₂ then (1 / 2 : ℝ) * (F p * G q) else 0) else 0) -
        (if a₂ = q then (if a₁ = p then (1 / (Module.finrank ℝ W : ℝ)) * (F p * G q) else 0)
          else 0) := by split_ifs <;> ring
    simp only [hq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  simp only [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

private lemma quadNormSq_symmActQuad_collapse {ι : Type*} [Fintype ι] (S : BilinForm ℝ W)
    (T : QuadForm) (h₁ : ∀ u v w z, T u v w z = -T v u w z)
    (h₂ : ∀ u v w z, T u v w z = -T u v z w) (hswap : ∀ u v w z, T u v w z = T w z u v)
    (b : OrthonormalBasis ι ℝ W) :
    quadHilbertSchmidtNormSq (symmActQuad S T) =
      4 * (∑ i, ∑ j, ∑ k, ∑ l, T (toEnd S (b i)) (b j) (b k) (b l) *
        T (toEnd S (b i)) (b j) (b k) (b l)) +
      4 * (∑ i, ∑ j, ∑ k, ∑ l, T (toEnd S (b i)) (b j) (b k) (b l) *
        T (b i) (toEnd S (b j)) (b k) (b l)) +
      8 * (∑ i, ∑ j, ∑ k, ∑ l, T (toEnd S (b i)) (b j) (b k) (b l) *
        T (b i) (b j) (toEnd S (b k)) (b l)) := by
  let t₁ (i j k l : ι) := T (toEnd S (b i)) (b j) (b k) (b l)
  let t₂ (i j k l : ι) := T (b i) (toEnd S (b j)) (b k) (b l)
  let t₃ (i j k l : ι) := T (b i) (b j) (toEnd S (b k)) (b l)
  let t₄ (i j k l : ι) := T (b i) (b j) (b k) (toEnd S (b l))
  rw [quadHilbertSchmidtNormSq_eq_sum _ b]
  have hexp (i j k l : ι) : (symmActQuad S T (b i) (b j) (b k) (b l)) ^ 2 =
      (t₁ i j k l * t₁ i j k l + t₂ i j k l * t₂ i j k l +
        t₃ i j k l * t₃ i j k l + t₄ i j k l * t₄ i j k l) +
      2 * (t₁ i j k l * t₂ i j k l + t₃ i j k l * t₄ i j k l) +
      2 * (t₁ i j k l * t₃ i j k l + t₁ i j k l * t₄ i j k l +
        t₂ i j k l * t₃ i j k l + t₂ i j k l * t₄ i j k l) := by
    simp only [symmActQuad_apply, t₁, t₂, t₃, t₄]; ring
  simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsw34 (f : ι → ι → ι → ι → ℝ) :
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, f i j l k :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have e22 : ∑ i, ∑ j, ∑ k, ∑ l, t₂ i j k l * t₂ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, t₁ i j k l * t₁ i j k l :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [t₁, t₂]; rw [h₁ (b _) (toEnd _ _)]; ring)
  have e33 : ∑ i, ∑ j, ∑ k, ∑ l, t₃ i j k l * t₃ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, t₁ i j k l * t₁ i j k l :=
    (sum4_swap_pairs _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [t₁, t₃]; rw [hswap (b _) (b _) (toEnd _ _) (b _)])
  have e44 : ∑ i, ∑ j, ∑ k, ∑ l, t₄ i j k l * t₄ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, t₁ i j k l * t₁ i j k l := by
    rw [hsw34, sum4_swap_pairs]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [t₁, t₄]; rw [hswap (b _) (b _) (b _) (toEnd _ _), h₁ (b _) (toEnd _ _)]; ring
  have e34 : ∑ i, ∑ j, ∑ k, ∑ l, t₃ i j k l * t₄ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, t₁ i j k l * t₂ i j k l :=
    (sum4_swap_pairs _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [t₁, t₂, t₃, t₄]
        rw [hswap (b _) (b _) (toEnd _ _) (b _), hswap (b _) (b _) (b _) (toEnd _ _)])
  have e14 : ∑ i, ∑ j, ∑ k, ∑ l, t₁ i j k l * t₄ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, t₁ i j k l * t₃ i j k l :=
    (hsw34 _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [t₁, t₃, t₄]
        rw [h₂ (toEnd _ _) (b _) (b _) (b _), h₂ (b _) (b _) (b _) (toEnd _ _)]; ring)
  have e23 : ∑ i, ∑ j, ∑ k, ∑ l, t₂ i j k l * t₃ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, t₁ i j k l * t₃ i j k l :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [t₁, t₂, t₃]
        rw [h₁ (b _) (toEnd _ _) (b _) (b _), h₁ (b _) (b _) (toEnd _ _) (b _)]; ring)
  have e24 : ∑ i, ∑ j, ∑ k, ∑ l, t₂ i j k l * t₄ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, t₁ i j k l * t₃ i j k l := by
    rw [Finset.sum_comm, hsw34]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [t₁, t₂, t₃, t₄]
        rw [h₁ (b _) (toEnd _ _) (b _) (b _), h₂ (toEnd _ _) (b _) (b _) (b _),
          h₁ (b _) (b _) (b _) (toEnd _ _), h₂ (b _) (b _) (b _) (toEnd _ _)]; ring
  rw [e22, e33, e44, e34, e14, e23, e24]; ring

/-- **Dai–Fu norm-sum identity**: for any trace-free Weyl-type quadrilinear form `T` on `W`
(`1 ≤ dim W`) and any orthonormal basis `S` of `TracelessSymmTwoTensor W`,
`∑ m, ‖S_m · T‖_HS² = (2 (n² + n - 8) / n) ‖T‖_HS²`. -/
theorem sum_quadHilbertSchmidtNormSq_symmActQuad_weyl {ι μ : Type*} [Fintype ι] [Fintype μ]
    (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0)
    (S : OrthonormalBasis μ ℝ (TracelessSymmTwoTensor W)) (hn : 1 ≤ Module.finrank ℝ W) :
    ∑ m, quadHilbertSchmidtNormSq (symmActQuad (S m).toBilinForm T) =
      (2 * ((Module.finrank ℝ W : ℝ) ^ 2 + (Module.finrank ℝ W : ℝ) - 8) /
        (Module.finrank ℝ W : ℝ)) * quadHilbertSchmidtNormSq T := by
  classical
  have hcard : (Fintype.card ι : ℝ) = (Module.finrank ℝ W : ℝ) := by
    rw [← Module.finrank_eq_card_basis b.toBasis]
  have hn' : (Module.finrank ℝ W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [quadNormSq_symmActQuad_collapse _ T h₁ h₂ hswap b, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have ht1 (m : μ) (i j k l : ι) : T (toEnd (S m).toBilinForm (b i)) (b j) (b k) (b l) =
      ∑ p, (S m).toBilinForm (b i) (b p) * T (b p) (b j) (b k) (b l) := by
    simp only [toEnd_apply_eq_sum _ b (b i), map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
  have ht2 (m : μ) (i j k l : ι) : T (b i) (toEnd (S m).toBilinForm (b j)) (b k) (b l) =
      ∑ p, (S m).toBilinForm (b j) (b p) * T (b i) (b p) (b k) (b l) := by
    simp only [toEnd_apply_eq_sum _ b (b j), map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
  have ht3 (m : μ) (i j k l : ι) : T (b i) (b j) (toEnd (S m).toBilinForm (b k)) (b l) =
      ∑ p, (S m).toBilinForm (b k) (b p) * T (b i) (b j) (b p) (b l) := by
    simp only [toEnd_apply_eq_sum _ b (b k), map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
  have hnorm : ∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b j) (b k) (b l) * T (b i) (b j) (b k) (b l) =
      quadHilbertSchmidtNormSq T := by
    rw [quadHilbertSchmidtNormSq_eq_sum T b]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  have hD : ∑ m, ∑ i, ∑ j, ∑ k, ∑ l, T (toEnd (S m).toBilinForm (b i)) (b j) (b k) (b l) *
        T (toEnd (S m).toBilinForm (b i)) (b j) (b k) (b l) =
      (((Module.finrank ℝ W : ℝ) ^ 2 + (Module.finrank ℝ W : ℝ) - 2) /
        (2 * (Module.finrank ℝ W : ℝ))) * quadHilbertSchmidtNormSq T := by
    rw [sum_pull_m_4]
    have hpt (i j k l : ι) :
        ∑ m, T (toEnd (S m).toBilinForm (b i)) (b j) (b k) (b l) *
            T (toEnd (S m).toBilinForm (b i)) (b j) (b k) (b l) =
          (1 / 2 : ℝ) * (∑ p, T (b p) (b j) (b k) (b l) * T (b p) (b j) (b k) (b l)) +
          ((1 / 2 : ℝ) - 1 / (Module.finrank ℝ W : ℝ)) *
            (T (b i) (b j) (b k) (b l) * T (b i) (b j) (b k) (b l)) := by
      simp_rw [ht1]; rw [sum_mul_symm_action_eq S b i i]; simp only [↓reduceIte, one_mul]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hconst : ∑ _i : ι, ∑ j, ∑ k, ∑ l, ∑ p,
          T (b p) (b j) (b k) (b l) * T (b p) (b j) (b k) (b l) =
        (Module.finrank ℝ W : ℝ) * quadHilbertSchmidtNormSq T := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; congr 1
      rw [← hnorm, Finset.sum_congr rfl fun _ _ ↦
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm, Finset.sum_comm]
    rw [hconst, hnorm]; field_simp; ring
  have hC12 : ∑ m, ∑ i, ∑ j, ∑ k, ∑ l, T (toEnd (S m).toBilinForm (b i)) (b j) (b k) (b l) *
        T (b i) (toEnd (S m).toBilinForm (b j)) (b k) (b l) =
      (-((Module.finrank ℝ W : ℝ) + 2) / (2 * (Module.finrank ℝ W : ℝ))) *
        quadHilbertSchmidtNormSq T := by
    rw [sum_pull_m_4]
    have hdiag (u v w : W) : T u u v w = 0 := by linarith [h₁ u u v w]
    have hpt (i j k l : ι) :
        ∑ m, T (toEnd (S m).toBilinForm (b i)) (b j) (b k) (b l) *
            T (b i) (toEnd (S m).toBilinForm (b j)) (b k) (b l) =
          (1 / 2 : ℝ) * (if i = j then
            ∑ p, T (b p) (b j) (b k) (b l) * T (b i) (b p) (b k) (b l) else 0) -
          (1 / (Module.finrank ℝ W : ℝ)) *
            (T (b i) (b j) (b k) (b l) * T (b i) (b j) (b k) (b l)) := by
      simp_rw [ht1, ht2]; rw [sum_mul_symm_action_eq S b i j, hdiag, zero_mul, add_zero]
      split_ifs <;> ring
    simp only [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hpull (i j : ι) :
        ∑ k, ∑ l, (if i = j then
            ∑ p, T (b p) (b j) (b k) (b l) * T (b i) (b p) (b k) (b l) else 0) =
          if i = j then
            ∑ k, ∑ l, ∑ p, T (b p) (b j) (b k) (b l) * T (b i) (b p) (b k) (b l) else 0 := by
      split_ifs <;> simp
    simp only [hpull, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hneg : ∑ i, ∑ k, ∑ l, ∑ p, T (b p) (b i) (b k) (b l) * T (b i) (b p) (b k) (b l) =
        -quadHilbertSchmidtNormSq T := by
      rw [← hnorm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [h₁ (b p) (b i), neg_mul]
    rw [hneg, hnorm]; field_simp; ring
  have hC13 : ∑ m, ∑ i, ∑ j, ∑ k, ∑ l, T (toEnd (S m).toBilinForm (b i)) (b j) (b k) (b l) *
        T (b i) (b j) (toEnd (S m).toBilinForm (b k)) (b l) =
      (((Module.finrank ℝ W : ℝ) - 4) / (4 * (Module.finrank ℝ W : ℝ))) *
        quadHilbertSchmidtNormSq T := by
    rw [sum_pull_m_4]
    have hpt (i j k l : ι) :
        ∑ m, T (toEnd (S m).toBilinForm (b i)) (b j) (b k) (b l) *
            T (b i) (b j) (toEnd (S m).toBilinForm (b k)) (b l) =
          (1 / 2 : ℝ) * (if i = k then
            ∑ p, T (b p) (b j) (b k) (b l) * T (b i) (b j) (b p) (b l) else 0) +
          (1 / 2 : ℝ) * (T (b k) (b j) (b k) (b l) * T (b i) (b j) (b i) (b l)) -
          (1 / (Module.finrank ℝ W : ℝ)) *
            (T (b i) (b j) (b k) (b l) * T (b i) (b j) (b k) (b l)) := by
      simp_rw [ht1, ht3]; rw [sum_mul_symm_action_eq S b i k]; split_ifs <;> ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have htrZero : ∑ i, ∑ j, ∑ k, ∑ l,
          T (b k) (b j) (b k) (b l) * T (b i) (b j) (b i) (b l) = 0 := by
      have hkill (j l : ι) : ∑ k, T (b k) (b j) (b k) (b l) = 0 := by
        have hf : ∑ k, T (b k) (b j) (b k) (b l) = -∑ k, T (b k) (b j) (b l) (b k) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ h₂ _ _ _ _
        rw [hf, htr, neg_zero]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun l _ ↦ by rw [← Finset.sum_mul, hkill j l, zero_mul]
    have hbianchi : ∑ i, ∑ j, ∑ k, ∑ l, (if i = k then
          ∑ p, T (b p) (b j) (b k) (b l) * T (b i) (b j) (b p) (b l) else 0) =
        (1 / 2 : ℝ) * quadHilbertSchmidtNormSq T := by
      have hpull (i j k : ι) :
          ∑ l, (if i = k then
              ∑ p, T (b p) (b j) (b k) (b l) * T (b i) (b j) (b p) (b l) else 0) =
            if i = k then
              ∑ l, ∑ p, T (b p) (b j) (b k) (b l) * T (b i) (b j) (b p) (b l) else 0 := by
        split_ifs <;> simp
      simp only [hpull, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hre : ∑ i, ∑ j, ∑ l, ∑ p, T (b p) (b j) (b i) (b l) * T (b i) (b j) (b p) (b l) =
          -(∑ j, ∑ i, ∑ p, ∑ l, T (b j) (b p) (b i) (b l) * T (b i) (b j) (b p) (b l)) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [h₁ (b p) (b j), neg_mul]
      rw [hre, (sum_bianchi_identities T h₁ h₂ hswap hcyc b).2]; ring
    rw [hbianchi, htrZero, hnorm]; field_simp; ring
  rw [hD, hC12, hC13]; field_simp; ring

/-- **Algebraic exclusion of eigenvalue multiplicity `(1, N - 1)` for a trace-free tensor**:
if `2 ≤ dim W`, `T` is antisymmetric in both pairs, pair-interchange symmetric, and trace-free,
and `quadSecondKindOp T` acts as `c • id` on `S₀ᗮ`, then `c = 0`. -/
theorem eq_zero_of_quadSecondKindOp_eq_smul_on_orth {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0)
    (hn : 2 ≤ Module.finrank ℝ W) (S₀ : TracelessSymmTwoTensor W) (c : ℝ)
    (hperp : ∀ X : TracelessSymmTwoTensor W, ⟪X, S₀⟫_ℝ = 0 →
      quadSecondKindOp T hswap X = c • X) : c = 0 := by
  let hS := isSymmetric_toEnd S₀.isSymm
  let e : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := hS.eigenvectorBasis rfl
  have hdiag (i j : _) (hij : i ≠ j) : S₀.toBilinForm (e i) (e j) = 0 := by
    rw [← inner_toEnd_apply, hS.apply_eigenvectorBasis rfl i, real_inner_smul_left,
      e.orthonormal.2 hij, mul_zero]
  have hT_off (i j : _) (hij : i ≠ j) : T (e i) (e j) (e j) (e i) = c := by
    have horth : ⟪offDiagUnit e hij, S₀⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_offDiagUnit_right, hdiag i j hij, mul_zero]
    have hev := congrArg (fun Y ↦ ⟪Y, offDiagUnit e hij⟫_ℝ) (hperp (offDiagUnit e hij) horth)
    rw [inner_quadSecondKindOp_offDiagUnit T h₁ h₂ hswap e hij, real_inner_smul_left,
      inner_offDiagUnit_self, mul_one] at hev; exact hev
  let j₀ : Fin (Module.finrank ℝ W) := ⟨0, by omega⟩
  have htr_e : ∑ i, T (e i) (e j₀) (e j₀) (e i) = 0 := by
    rw [sum_contract_first_last_eq T e b (e j₀) (e j₀), htr]
  have hjj : T (e j₀) (e j₀) (e j₀) (e j₀) = 0 := by linarith [h₁ (e j₀) (e j₀) (e j₀) (e j₀)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hjj, zero_add] at htr_e
  have hconst : ∑ i ∈ Finset.univ.erase j₀, T (e i) (e j₀) (e j₀) (e i) =
      ((Module.finrank ℝ W - 1 : ℕ) : ℝ) * c := by
    rw [Finset.sum_congr rfl fun i hi ↦ hT_off i j₀ (Finset.mem_erase.mp hi).1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hconst] at htr_e
  exact (mul_eq_zero.mp htr_e).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- Full Weyl vanishing under multiplicity `(1, N - 1)`: if in addition `T` satisfies the first
Bianchi identity, then `c = 0` and `T = 0`. -/
theorem eq_zero_of_quadSecondKindOp_eq_smul_on_orth_weyl {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0)
    (hn : 2 ≤ Module.finrank ℝ W) (S₀ : TracelessSymmTwoTensor W) (c : ℝ)
    (hperp : ∀ X : TracelessSymmTwoTensor W, ⟪X, S₀⟫_ℝ = 0 →
      quadSecondKindOp T hswap X = c • X) : c = 0 ∧ T = 0 := by
  have hc0 : c = 0 := eq_zero_of_quadSecondKindOp_eq_smul_on_orth T h₁ h₂ hswap htr hn S₀ c hperp
  refine ⟨hc0, ?_⟩
  have hzero_op : quadSecondKindOp T hswap = 0 := by
    by_cases hS0 : S₀ = 0
    · ext1 X; simpa [hc0] using hperp X (by simp [hS0])
    · let u : TracelessSymmTwoTensor W := ‖S₀‖⁻¹ • S₀
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hS0)]
      have hS0_eq : S₀ = ‖S₀‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hS0)]
      have hact (X : TracelessSymmTwoTensor W) :
          quadSecondKindOp T hswap X = ⟪u, X⟫_ℝ • quadSecondKindOp T hswap u := by
        have hY : ⟪X - ⟪u, X⟫_ℝ • u, S₀⟫_ℝ = 0 := by
          have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
          rw [hS0_eq, inner_sub_left]
          simp only [real_inner_smul_right, real_inner_smul_left, huu, real_inner_comm X u]; ring
        have h0 := hperp (X - ⟪u, X⟫_ℝ • u) hY
        rw [hc0, zero_smul, map_sub, map_smul, sub_eq_zero] at h0; exact h0
      have htr_op := trace_quadSecondKindOp_eq_zero T h₁ h₂ hswap htr
      let E := stdOrthonormalBasis ℝ (TracelessSymmTwoTensor W)
      rw [LinearMap.trace_eq_sum_inner _ E] at htr_op
      have huu : ⟪u, quadSecondKindOp T hswap u⟫_ℝ = 0 := by
        have hs : ∑ m, ⟪E m, quadSecondKindOp T hswap (E m)⟫_ℝ =
            ⟪u, quadSecondKindOp T hswap u⟫_ℝ := by
          rw [← E.sum_inner_mul_inner u (quadSecondKindOp T hswap u)]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [hact (E m), real_inner_smul_right]
        linarith
      have hwu : quadSecondKindOp T hswap u = 0 := ext_inner_right ℝ fun Z ↦ by
        rw [isSymmetric_quadSecondKindOp T h₁ h₂ hswap, hact Z, real_inner_smul_right, huu,
          mul_zero, inner_zero_left]
      ext1 X; rw [hact X, hwu, smul_zero, LinearMap.zero_apply]
  have hnorm0 : (3 / 4 : ℝ) * quadHilbertSchmidtNormSq T = 0 := by
    rw [← trace_comp_self_quadSecondKindOp_weyl T h₁ h₂ hswap hcyc htr, hzero_op,
      LinearMap.zero_comp, map_zero]
  exact quadHilbertSchmidtNormSq_eq_zero_iff.mp (by linarith)

end QuadSecondKind
end LinearMap.BilinForm

end
