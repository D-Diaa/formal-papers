/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Unit

import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.TensorProduct

/-!
# Tensor Products of Integral Symmetric Lattices

Given integral symmetric lattices `L₁` in `V₁` and `L₂` in `V₂` over `ℚ`, their ambient rational
tensor product `V₁ ⊗[ℚ] V₂` carries the symmetric rational bilinear form `B₁.tmul B₂`
characterized on pure tensors by `(B₁.tmul B₂) (u₁ ⊗ₜ u₂) (v₁ ⊗ₜ v₂) = B₁ u₁ v₁ * B₂ u₂ v₂`,
and the `ℤ`-span of `{x₁ ⊗ₜ[ℚ] x₂ | x₁ ∈ L₁.carrier, x₂ ∈ L₂.carrier}` forms a full integral
lattice `PaperLib.IntegralLattice.tensorProduct L₁ L₂`.

This module establishes the carrier isomorphism `(L₁ ⊗[ℤ] L₂) ≃ₗ[ℤ] tensorProduct L₁ L₂`,
Kronecker Gram matrices, rank/determinant/discriminant laws, nondegeneracy and dual-carrier
tensor equivalences, unimodularity and evenness propagation with concrete parity witnesses,
inertia/signature and definiteness formulas, and monoidal lattice isometries (functoriality,
braiding, associativity, `orthogonalSum` distributivity, and `rankOne a ⊗ L ≃ a • L`). All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.IntegralLattice.submoduleTmulEquiv`: canonical `ℤ`-linear equivalence from
  `S₁ ⊗[ℤ] S₂` onto the pure-tensor span of full lattices `S₁` and `S₂`.
* `PaperLib.IntegralLattice.tensorProduct`: the tensor product `L₁ ⊗ L₂` of two integral symmetric
  lattices in `V₁ ⊗[ℚ] V₂`.
* `PaperLib.IntegralLattice.tensorProductTmul`: pure-tensor inclusion into `tensorProduct L₁ L₂`.
* `PaperLib.IntegralLattice.tensorProductBasis`: `ℤ`-basis `(b₁ i ⊗ₜ[ℚ] b₂ j)` induced by
  `ℤ`-bases `b₁` of `L₁` and `b₂` of `L₂`.
* `PaperLib.IntegralLattice.tensorProductCarrierEquiv`,
  `PaperLib.IntegralLattice.tensorProductCarrierIsometry`: canonical isometric `ℤ`-linear
  equivalence `L₁ ⊗[ℤ] L₂ ≃ₗ[ℤ] tensorProduct L₁ L₂`.
* `PaperLib.IntegralLattice.tensorProductDualCarrierEquiv`: canonical `ℤ`-linear equivalence
  `L₁.dualCarrier ⊗[ℤ] L₂.dualCarrier ≃ₗ[ℤ] (tensorProduct L₁ L₂).dualCarrier` for nondegenerate
  lattices.
* `PaperLib.IntegralLattice.Isometry.tensorProduct`,
  `PaperLib.IntegralLattice.Isometry.tensorProductComm`,
  `PaperLib.IntegralLattice.Isometry.tensorProductAssoc`,
  `PaperLib.IntegralLattice.Isometry.tensorProductOrthogonalSum`,
  `PaperLib.IntegralLattice.Isometry.orthogonalSumTensorProduct`,
  `PaperLib.IntegralLattice.Isometry.rankOneTensorProduct`: monoidal lattice isometries.

## Main results

* `PaperLib.IntegralLattice.gramMatrix_tensorProductBasis`,
  `PaperLib.IntegralLattice.gramDet_tensorProductBasis`,
  `PaperLib.IntegralLattice.finrank_tensorProduct`,
  `PaperLib.IntegralLattice.determinant_tensorProduct`,
  `PaperLib.IntegralLattice.discriminant_tensorProduct`: Kronecker Gram, rank, determinant, and
  discriminant formulas.
* `PaperLib.IntegralLattice.instIsNondegenerateTensorProduct`,
  `PaperLib.IntegralLattice.isNondegenerate_tensorProduct_iff`,
  `PaperLib.IntegralLattice.dualCarrier_tensorProduct`,
  `PaperLib.IntegralLattice.IsUnimodular.tensorProduct`,
  `PaperLib.IntegralLattice.isUnimodular_tensorProduct_iff`,
  `PaperLib.IntegralLattice.isEven_tensorProduct`,
  `PaperLib.IntegralLattice.isEven_unitLattice_fin_two_tensorProduct_a1`,
  `PaperLib.IntegralLattice.not_isEven_unitLattice_fin_two_tensorProduct_self`: nondegeneracy,
  dual carrier, unimodularity, and evenness propagation with concrete parity witnesses.
* `PaperLib.IntegralLattice.norm_tensorProduct_eq_tmul`,
  `PaperLib.IntegralLattice.sigPos_tensorProduct`,
  `PaperLib.IntegralLattice.sigNeg_tensorProduct`,
  `PaperLib.IntegralLattice.sigNull_tensorProduct`,
  `PaperLib.IntegralLattice.IsPosDef.tensorProduct`,
  `PaperLib.IntegralLattice.IsNegDef.tensorProduct_isPosDef`,
  `PaperLib.IntegralLattice.IsPosDef.tensorProduct_isNegDef`,
  `PaperLib.IntegralLattice.IsNegDef.tensorProduct_isPosDef_left`: inertia and definiteness laws.

## References

* [J.-P. Serre, *A Course in Arithmetic*][serre1973] (1973), Graduate Texts in Mathematics 7, Ch. V
  (Quadratic Forms), MR344216.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. XV--XVI (Bilinear
  Forms and Tensor Products), doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic
  Forms*][elman-karpenko-merkurjev-2008] (2008), AMS Colloquium Publications 56, Ch. I--II,
  doi:10.1090/coll/056, ISBN 978-0-8218-4329-1, MR2427530.

## Tags

integral lattice, tensor product, Kronecker product, discriminant, signature, unimodular lattice,
even lattice, isometry
-/

public section

namespace PaperLib.IntegralLattice

open scoped TensorProduct Kronecker
open Module TauCeti.IntegralLattice

universe u₁ u₂ u₃ w₁ w₂

/-! ### 1. Pure-tensor submodule spans, bases, and Kronecker Gram invariants -/

private abbrev tmulSub {A B : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (S₁ : Submodule ℤ A) (S₂ : Submodule ℤ B) : Submodule ℤ (A ⊗[ℚ] B) :=
  Submodule.map₂ ((TensorProduct.mk ℚ A B).restrictScalars₁₂ ℤ ℤ) S₁ S₂

private theorem mem_tmulSub {A B : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B]
    [Module ℚ B] {S₁ : Submodule ℤ A} {S₂ : Submodule ℤ B} {a : A} {b : B}
    (ha : a ∈ S₁) (hb : b ∈ S₂) : a ⊗ₜ[ℚ] b ∈ tmulSub S₁ S₂ :=
  Submodule.apply_mem_map₂ ((TensorProduct.mk ℚ A B).restrictScalars₁₂ ℤ ℤ) ha hb

section CarrierAndInvariants

variable {V₁ : Type u₁} {V₂ : Type u₂}
  [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]

private theorem mapTwo_tmul_eq_span (S₁ : Submodule ℤ V₁) (S₂ : Submodule ℤ V₂) :
    tmulSub S₁ S₂ = Submodule.span ℤ {z | ∃ x₁ ∈ S₁, ∃ x₂ ∈ S₂, x₁ ⊗ₜ[ℚ] x₂ = z} := by
  dsimp only [tmulSub]
  conv_lhs => rw [← S₁.span_eq, ← S₂.span_eq, Submodule.map₂_span_span]
  rfl

private theorem mapTwo_span_range_eq_span_range_tensorProduct {ι₁ ι₂ : Type*}
    (e₁ : Basis ι₁ ℚ V₁) (e₂ : Basis ι₂ ℚ V₂) :
    tmulSub (Submodule.span ℤ (Set.range e₁)) (Submodule.span ℤ (Set.range e₂)) =
      Submodule.span ℤ (Set.range (e₁.tensorProduct e₂)) := by
  dsimp only [tmulSub]
  rw [Submodule.map₂_span_span]
  congr 1
  ext z
  simp only [Set.mem_image2, Set.mem_range, exists_exists_eq_and, Prod.exists,
    Basis.tensorProduct_apply]
  rfl

private theorem mapTwo_tmul_eq_span_tensorProduct {S₁ : Submodule ℤ V₁} {S₂ : Submodule ℤ V₂}
    [Submodule.IsFullLattice ℚ S₁] [Submodule.IsFullLattice ℚ S₂] {ι₁ ι₂ : Type*}
    (b₁ : Basis ι₁ ℤ S₁) (b₂ : Basis ι₂ ℤ S₂) :
    tmulSub S₁ S₂ =
      Submodule.span ℤ
        (Set.range ((b₁.extendOfIsFullLattice ℚ).tensorProduct (b₂.extendOfIsFullLattice ℚ))) :=
  (congrArg₂ tmulSub (b₁.span_range_extendOfIsFullLattice (K := ℚ)).symm
    (b₂.span_range_extendOfIsFullLattice (K := ℚ)).symm).trans
    (mapTwo_span_range_eq_span_range_tensorProduct
      (b₁.extendOfIsFullLattice ℚ) (b₂.extendOfIsFullLattice ℚ))

private theorem tmul_mem_dualSubmodule_tmulSub
    {B₁ : LinearMap.BilinForm ℚ V₁} {B₂ : LinearMap.BilinForm ℚ V₂}
    {S₁ : Submodule ℤ V₁} {S₂ : Submodule ℤ V₂} {y₁ : V₁} {y₂ : V₂}
    (hy₁ : y₁ ∈ B₁.dualSubmodule S₁) (hy₂ : y₂ ∈ B₂.dualSubmodule S₂) :
    y₁ ⊗ₜ[ℚ] y₂ ∈ LinearMap.BilinForm.dualSubmodule (B₁.tmul B₂) (tmulSub S₁ S₂) := by
  rw [LinearMap.BilinForm.mem_dualSubmodule, mapTwo_tmul_eq_span]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
    rw [LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]
    simpa only [mul_one] using Submodule.mul_mem_mul (hy₁ x₁ hx₁) (hy₂ x₂ hx₂)
  | zero => simp only [map_zero, Submodule.zero_mem]
  | add u v _ _ hu hv => simp only [map_add, Submodule.add_mem _ hu hv]
  | smul c u _ hu =>
    rw [map_zsmul]
    exact Submodule.smul_mem _ c hu

/-- Pure-tensor span of two full rational lattices is a full rational lattice. -/
scoped instance instIsFullLatticeMapTwoTmul (S₁ : Submodule ℤ V₁) (S₂ : Submodule ℤ V₂)
    [Submodule.IsFullLattice ℚ S₁] [Submodule.IsFullLattice ℚ S₂] :
    (Submodule.map₂ ((TensorProduct.mk ℚ V₁ V₂).restrictScalars₁₂ ℤ ℤ) S₁ S₂).IsFullLattice ℚ := by
  have := Submodule.IsLattice.free ℚ S₁
  have := Submodule.IsLattice.finite ℚ S₁
  have := Submodule.IsLattice.free ℚ S₂
  have := Submodule.IsLattice.finite ℚ S₂
  change (tmulSub S₁ S₂).IsFullLattice ℚ
  rw [mapTwo_tmul_eq_span_tensorProduct (Module.Free.chooseBasis ℤ S₁)
    (Module.Free.chooseBasis ℤ S₂)]
  exact isFullLattice_span_basis _

/-- Pure-tensor span of two full rational lattices is a rational lattice. -/
scoped instance instIsLatticeMapTwoTmul (S₁ : Submodule ℤ V₁) (S₂ : Submodule ℤ V₂)
    [Submodule.IsFullLattice ℚ S₁] [Submodule.IsFullLattice ℚ S₂] :
    (Submodule.map₂ ((TensorProduct.mk ℚ V₁ V₂).restrictScalars₁₂ ℤ ℤ) S₁ S₂).IsLattice ℚ :=
  (instIsFullLatticeMapTwoTmul S₁ S₂).toIsLattice

/-- Canonical `ℤ`-linear map from `S₁ ⊗[ℤ] S₂` to the pure-tensor span of `S₁` and `S₂`. -/
def submoduleTmulLinearMap (S₁ : Submodule ℤ V₁) (S₂ : Submodule ℤ V₂) :
    (S₁ ⊗[ℤ] S₂) →ₗ[ℤ]
      Submodule.map₂ ((TensorProduct.mk ℚ V₁ V₂).restrictScalars₁₂ ℤ ℤ) S₁ S₂ :=
  TensorProduct.lift (R := ℤ)
    { toFun := fun x₁ ↦
        { toFun := fun x₂ ↦ ⟨(x₁ : V₁) ⊗ₜ[ℚ] (x₂ : V₂), mem_tmulSub x₁.2 x₂.2⟩
          map_add' := fun _ _ ↦ Subtype.ext (TensorProduct.tmul_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (by simp [TensorProduct.tmul_smul]) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (TensorProduct.add_tmul _ _ _)
      map_smul' := fun _ _ ↦
        LinearMap.ext fun _ ↦ Subtype.ext (by simp [TensorProduct.smul_tmul']) }

/-- Ambient evaluation of `submoduleTmulLinearMap` on a pure tensor. -/
@[simp]
theorem coe_submoduleTmulLinearMap_tmul (S₁ : Submodule ℤ V₁) (S₂ : Submodule ℤ V₂)
    (x₁ : S₁) (x₂ : S₂) :
    (submoduleTmulLinearMap S₁ S₂ (x₁ ⊗ₜ[ℤ] x₂) : V₁ ⊗[ℚ] V₂) = (x₁ : V₁) ⊗ₜ[ℚ] (x₂ : V₂) := by
  rfl

/-- `submoduleTmulLinearMap S₁ S₂` is bijective when `S₁` and `S₂` are full lattices. -/
theorem bijective_submoduleTmulLinearMap (S₁ : Submodule ℤ V₁) (S₂ : Submodule ℤ V₂)
    [Submodule.IsFullLattice ℚ S₁] [Submodule.IsFullLattice ℚ S₂] :
    Function.Bijective (submoduleTmulLinearMap S₁ S₂) := by
  classical
  have := Submodule.IsLattice.free ℚ S₁
  have := Submodule.IsLattice.finite ℚ S₁
  have := Submodule.IsLattice.free ℚ S₂
  have := Submodule.IsLattice.finite ℚ S₂
  let b₁ := Module.Free.chooseBasis ℤ S₁
  let b₂ := Module.Free.chooseBasis ℤ S₂
  let b := b₁.tensorProduct b₂
  let bT : Basis _ ℤ (tmulSub S₁ S₂) :=
    (((b₁.extendOfIsFullLattice ℚ).tensorProduct
        (b₂.extendOfIsFullLattice ℚ)).restrictScalars ℤ).map
      (LinearEquiv.ofEq _ _ (mapTwo_tmul_eq_span_tensorProduct b₁ b₂).symm)
  have hf : ∀ z, submoduleTmulLinearMap S₁ S₂ z = b.equiv bT (Equiv.refl _) z := fun z ↦ by
    rw [← b.sum_repr z]
    simp only [map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ congrArg (_ • ·) (Subtype.ext ?_)
    rw [Basis.equiv_apply, Equiv.refl_apply, show b (i, j) = b₁ i ⊗ₜ[ℤ] b₂ j from
      Basis.tensorProduct_apply b₁ b₂ i j, coe_submoduleTmulLinearMap_tmul]
    simp only [bT, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.restrictScalars_apply,
      Basis.tensorProduct_apply, Basis.extendOfIsFullLattice_apply]
  exact (funext hf : ⇑(submoduleTmulLinearMap S₁ S₂) = _) ▸ (b.equiv bT (Equiv.refl _)).bijective

/-- Canonical `ℤ`-linear equivalence from `S₁ ⊗[ℤ] S₂` to the pure-tensor span of `S₁` and `S₂`.
-/
noncomputable def submoduleTmulEquiv (S₁ : Submodule ℤ V₁) (S₂ : Submodule ℤ V₂)
    [Submodule.IsFullLattice ℚ S₁] [Submodule.IsFullLattice ℚ S₂] :
    (S₁ ⊗[ℤ] S₂) ≃ₗ[ℤ]
      Submodule.map₂ ((TensorProduct.mk ℚ V₁ V₂).restrictScalars₁₂ ℤ ℤ) S₁ S₂ :=
  LinearEquiv.ofBijective (submoduleTmulLinearMap S₁ S₂) (bijective_submoduleTmulLinearMap S₁ S₂)

/-- Ambient evaluation of `submoduleTmulEquiv` on a pure tensor. -/
@[simp]
theorem coe_submoduleTmulEquiv_tmul (S₁ : Submodule ℤ V₁) (S₂ : Submodule ℤ V₂)
    [Submodule.IsFullLattice ℚ S₁] [Submodule.IsFullLattice ℚ S₂] (x₁ : S₁) (x₂ : S₂) :
    (submoduleTmulEquiv S₁ S₂ (x₁ ⊗ₜ[ℤ] x₂) : V₁ ⊗[ℚ] V₂) = (x₁ : V₁) ⊗ₜ[ℚ] (x₂ : V₂) := by
  rw [submoduleTmulEquiv, LinearEquiv.ofBijective_apply, coe_submoduleTmulLinearMap_tmul]

/-- The tensor product $L_1 \otimes L_2$ of two integral symmetric lattices in
$V_1 \otimes_{\mathbb{Q}} V_2$, with ambient rational form $B_1 \otimes B_2$ and carrier generated
by pure tensors $x_1 \otimes_{\mathbb{Q}} x_2$ ($x_1 \in L_1$, $x_2 \in L_2$). -/
@[expose]
def tensorProduct (L₁ : TauCeti.IntegralLattice V₁) (L₂ : TauCeti.IntegralLattice V₂) :
    TauCeti.IntegralLattice (V₁ ⊗[ℚ] V₂) where
  carrier := Submodule.map₂ ((TensorProduct.mk ℚ V₁ V₂).restrictScalars₁₂ ℤ ℤ)
    L₁.carrier L₂.carrier
  form := L₁.form.tmul L₂.form
  isFullLattice := instIsFullLatticeMapTwoTmul L₁.carrier L₂.carrier
  isSymm := LinearMap.BilinForm.isSymm_iff.mpr <|
    (LinearMap.BilinForm.isSymm_iff.mp L₁.isSymm).tmul
      (LinearMap.BilinForm.isSymm_iff.mp L₂.isSymm)
  le_dual := by
    rw [Submodule.map₂_le]
    intro x₁ hx₁ x₂ hx₂
    exact tmul_mem_dualSubmodule_tmulSub (L₁.le_dual hx₁) (L₂.le_dual hx₂)

/-- Unfolding `tensorProduct` into its `ofSubmodule` constructor. -/
theorem tensorProduct_def (L₁ : TauCeti.IntegralLattice V₁) (L₂ : TauCeti.IntegralLattice V₂) :
    tensorProduct L₁ L₂ = ofSubmodule
      (Submodule.map₂ ((TensorProduct.mk ℚ V₁ V₂).restrictScalars₁₂ ℤ ℤ) L₁.carrier L₂.carrier)
      (L₁.form.tmul L₂.form) (tensorProduct L₁ L₂).isSymm (tensorProduct L₁ L₂).le_dual :=
  TauCeti.IntegralLattice.ext (ofSubmodule_carrier _ _ _ _).symm (ofSubmodule_form _ _ _ _).symm

/-- Carrier of `tensorProduct L₁ L₂` as `Submodule.map₂` of pure tensors. -/
@[grind =]
theorem tensorProduct_carrier (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) :
    (tensorProduct L₁ L₂).carrier =
      Submodule.map₂ ((TensorProduct.mk ℚ V₁ V₂).restrictScalars₁₂ ℤ ℤ) L₁.carrier L₂.carrier := by
  rfl

/-- The carrier of `tensorProduct L₁ L₂` is the `ℤ`-span of pure lattice tensors. -/
theorem tensorProduct_carrier_eq_span (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) :
    (tensorProduct L₁ L₂).carrier =
      Submodule.span ℤ {z | ∃ x₁ ∈ L₁.carrier, ∃ x₂ ∈ L₂.carrier, x₁ ⊗ₜ[ℚ] x₂ = z} :=
  mapTwo_tmul_eq_span L₁.carrier L₂.carrier

/-- Every pure tensor of lattice vectors belongs to the carrier of `tensorProduct L₁ L₂`. -/
theorem tmul_mem_tensorProduct_carrier {L₁ : TauCeti.IntegralLattice V₁}
    {L₂ : TauCeti.IntegralLattice V₂} {x₁ : V₁} {x₂ : V₂}
    (hx₁ : x₁ ∈ L₁.carrier) (hx₂ : x₂ ∈ L₂.carrier) :
    x₁ ⊗ₜ[ℚ] x₂ ∈ (tensorProduct L₁ L₂).carrier :=
  mem_tmulSub hx₁ hx₂

/-- Ambient rational bilinear form of `tensorProduct L₁ L₂`. -/
@[simp, grind =]
theorem tensorProduct_form (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) :
    (tensorProduct L₁ L₂).form = L₁.form.tmul L₂.form := by
  rfl

/-- On pure tensors, the ambient rational form of `tensorProduct L₁ L₂` multiplies pairings. -/
@[grind =]
theorem tensorProduct_form_tmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (u₁ v₁ : V₁) (u₂ v₂ : V₂) :
    (tensorProduct L₁ L₂).form (u₁ ⊗ₜ[ℚ] u₂) (v₁ ⊗ₜ[ℚ] v₂) = L₁.form u₁ v₁ * L₂.form u₂ v₂ := by
  rw [tensorProduct_form, LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

/-- On pure tensors, the rational norm of `tensorProduct L₁ L₂` multiplies the factor norms. -/
@[simp, grind =]
theorem tensorProduct_norm_tmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (u₁ : V₁) (u₂ : V₂) :
    (tensorProduct L₁ L₂).norm (u₁ ⊗ₜ[ℚ] u₂) = L₁.norm u₁ * L₂.norm u₂ := by
  rw [norm_apply, norm_apply, norm_apply, tensorProduct_form_tmul]

/-- Pure-tensor embedding of a pair of carrier elements into `tensorProduct L₁ L₂`. -/
def tensorProductTmul (L₁ : TauCeti.IntegralLattice V₁) (L₂ : TauCeti.IntegralLattice V₂)
    (x₁ : L₁) (x₂ : L₂) : tensorProduct L₁ L₂ :=
  ⟨(x₁ : V₁) ⊗ₜ[ℚ] (x₂ : V₂), tmul_mem_tensorProduct_carrier x₁.2 x₂.2⟩

/-- Ambient coercion of `tensorProductTmul L₁ L₂ x₁ x₂` equals `(x₁ : V₁) ⊗ₜ[ℚ] (x₂ : V₂)`. -/
@[simp, grind =]
theorem coe_tensorProductTmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (x₁ : L₁) (x₂ : L₂) :
    (tensorProductTmul L₁ L₂ x₁ x₂ : V₁ ⊗[ℚ] V₂) = (x₁ : V₁) ⊗ₜ[ℚ] (x₂ : V₂) := by
  rfl

/-- Integral pairing of `tensorProduct L₁ L₂` on pure tensors multiplies the factor pairings. -/
@[simp, grind =]
theorem integralForm_tensorProductTmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (x₁ y₁ : L₁) (x₂ y₂ : L₂) :
    (tensorProduct L₁ L₂).integralForm (tensorProductTmul L₁ L₂ x₁ x₂)
        (tensorProductTmul L₁ L₂ y₁ y₂) = L₁.integralForm x₁ y₁ * L₂.integralForm x₂ y₂ :=
  Int.cast_injective (α := ℚ) (by
    rw [integralForm_cast, Int.cast_mul, integralForm_cast, integralForm_cast,
      coe_tensorProductTmul, coe_tensorProductTmul, tensorProduct_form_tmul])

/-- Integral norm of `tensorProduct L₁ L₂` on a pure tensor multiplies the factor norms. -/
@[simp, grind =]
theorem integralNorm_tensorProductTmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (x₁ : L₁) (x₂ : L₂) :
    (tensorProduct L₁ L₂).integralNorm (tensorProductTmul L₁ L₂ x₁ x₂) =
      L₁.integralNorm x₁ * L₂.integralNorm x₂ := by
  rw [integralNorm_apply, integralNorm_apply, integralNorm_apply, integralForm_tensorProductTmul]

/-- The carrier of `tensorProduct L₁ L₂` equals the `ℤ`-span of the tensor product of any two
extended carrier bases. -/
theorem tensorProduct_carrier_eq_span_tensorProduct (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) {ι₁ ι₂ : Type*} (b₁ : Basis ι₁ ℤ L₁) (b₂ : Basis ι₂ ℤ L₂) :
    (tensorProduct L₁ L₂).carrier =
      Submodule.span ℤ
        (Set.range ((b₁.extendOfIsFullLattice ℚ).tensorProduct (b₂.extendOfIsFullLattice ℚ))) :=
  mapTwo_tmul_eq_span_tensorProduct b₁ b₂

/-- The `ℤ`-basis `(b₁ i ⊗ₜ[ℚ] b₂ j)` of `tensorProduct L₁ L₂` induced by `ℤ`-bases `b₁` of `L₁`
and `b₂` of `L₂`. -/
noncomputable def tensorProductBasis (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) {ι₁ ι₂ : Type*}
    (b₁ : Basis ι₁ ℤ L₁) (b₂ : Basis ι₂ ℤ L₂) :
    Basis (ι₁ × ι₂) ℤ (tensorProduct L₁ L₂) :=
  (((b₁.extendOfIsFullLattice ℚ).tensorProduct (b₂.extendOfIsFullLattice ℚ)).restrictScalars ℤ).map
    (LinearEquiv.ofEq _ _ (tensorProduct_carrier_eq_span_tensorProduct L₁ L₂ b₁ b₂).symm)

/-- Ambient pure-tensor evaluation of `tensorProductBasis`. -/
@[simp, grind =]
theorem coe_tensorProductBasis_apply (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) {ι₁ ι₂ : Type*}
    (b₁ : Basis ι₁ ℤ L₁) (b₂ : Basis ι₂ ℤ L₂) (p : ι₁ × ι₂) :
    (tensorProductBasis L₁ L₂ b₁ b₂ p : V₁ ⊗[ℚ] V₂) = (b₁ p.1 : V₁) ⊗ₜ[ℚ] (b₂ p.2 : V₂) := by
  rw [tensorProductBasis, Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Basis.restrictScalars_apply, Basis.tensorProduct_apply',
    Module.Basis.extendOfIsFullLattice_apply, Basis.extendOfIsFullLattice_apply]

/-- Carrier-level pure-tensor evaluation of `tensorProductBasis`. -/
theorem tensorProductBasis_apply (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) {ι₁ ι₂ : Type*}
    (b₁ : Basis ι₁ ℤ L₁) (b₂ : Basis ι₂ ℤ L₂) (i₁ : ι₁) (i₂ : ι₂) :
    tensorProductBasis L₁ L₂ b₁ b₂ (i₁, i₂) = tensorProductTmul L₁ L₂ (b₁ i₁) (b₂ i₂) :=
  Subtype.ext (coe_tensorProductBasis_apply L₁ L₂ b₁ b₂ (i₁, i₂))

/-- Canonical `ℤ`-linear equivalence `L₁ ⊗[ℤ] L₂ ≃ₗ[ℤ] tensorProduct L₁ L₂` sending
`x₁ ⊗ₜ[ℤ] x₂` to `⟨(x₁ : V₁) ⊗ₜ[ℚ] (x₂ : V₂), ...⟩`. -/
noncomputable def tensorProductCarrierEquiv (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) :
    (L₁ ⊗[ℤ] L₂) ≃ₗ[ℤ] tensorProduct L₁ L₂ :=
  submoduleTmulEquiv L₁.carrier L₂.carrier

/-- Ambient evaluation of `tensorProductCarrierEquiv` on a pure tensor. -/
@[simp, grind =]
theorem coe_tensorProductCarrierEquiv_tmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (x₁ : L₁) (x₂ : L₂) :
    (tensorProductCarrierEquiv L₁ L₂ (x₁ ⊗ₜ[ℤ] x₂) : V₁ ⊗[ℚ] V₂) = (x₁ : V₁) ⊗ₜ[ℚ] (x₂ : V₂) :=
  coe_submoduleTmulEquiv_tmul L₁.carrier L₂.carrier x₁ x₂

/-- Carrier-level evaluation of `tensorProductCarrierEquiv` on a pure tensor. -/
theorem tensorProductCarrierEquiv_tmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (x₁ : L₁) (x₂ : L₂) :
    tensorProductCarrierEquiv L₁ L₂ (x₁ ⊗ₜ[ℤ] x₂) = tensorProductTmul L₁ L₂ x₁ x₂ :=
  Subtype.ext (coe_tensorProductCarrierEquiv_tmul L₁ L₂ x₁ x₂)

/-- Inverse evaluation of `tensorProductCarrierEquiv` on a pure tensor `tensorProductTmul`. -/
@[simp]
theorem tensorProductCarrierEquiv_symm_tmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (x₁ : L₁) (x₂ : L₂) :
    (tensorProductCarrierEquiv L₁ L₂).symm (tensorProductTmul L₁ L₂ x₁ x₂) = x₁ ⊗ₜ[ℤ] x₂ :=
  (tensorProductCarrierEquiv L₁ L₂).symm_apply_eq.mpr
    (tensorProductCarrierEquiv_tmul L₁ L₂ x₁ x₂).symm

/-- The canonical carrier equivalence `L₁ ⊗[ℤ] L₂ ≃ₗ[ℤ] tensorProduct L₁ L₂` intertwines
`L₁.integralForm.tmul L₂.integralForm` with `(tensorProduct L₁ L₂).integralForm`. -/
theorem integralForm_tensorProductCarrierEquiv (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (z w : L₁ ⊗[ℤ] L₂) :
    (tensorProduct L₁ L₂).integralForm (tensorProductCarrierEquiv L₁ L₂ z)
        (tensorProductCarrierEquiv L₁ L₂ w) =
      (L₁.integralForm.tmul L₂.integralForm) z w := by
  induction z using TensorProduct.inductionOn with
  | tmul x₁ x₂ =>
    induction w using TensorProduct.inductionOn with
    | tmul y₁ y₂ =>
      rw [tensorProductCarrierEquiv_tmul, tensorProductCarrierEquiv_tmul,
        integralForm_tensorProductTmul, LinearMap.BilinForm.tensorDistrib_tmul,
        smul_eq_mul, mul_comm]
    | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, LinearMap.add_apply, hz₁, hz₂]

/-- Bundled `ℤ`-bilinear isometric equivalence between `L₁.integralForm.tmul L₂.integralForm` on
`L₁ ⊗[ℤ] L₂` and `(tensorProduct L₁ L₂).integralForm`. -/
noncomputable def tensorProductCarrierIsometry (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) :
    LinearMap.BilinForm.IsometryEquiv
      (L₁.integralForm.tmul L₂.integralForm) (tensorProduct L₁ L₂).integralForm where
  toLinearEquiv := tensorProductCarrierEquiv L₁ L₂
  map_app' := integralForm_tensorProductCarrierEquiv L₁ L₂

/-- Forward evaluation of `tensorProductCarrierIsometry` agrees with `tensorProductCarrierEquiv`.
-/
@[simp]
theorem tensorProductCarrierIsometry_apply (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (z : L₁ ⊗[ℤ] L₂) :
    tensorProductCarrierIsometry L₁ L₂ z = tensorProductCarrierEquiv L₁ L₂ z := by
  rfl

/-- Inverse evaluation of `tensorProductCarrierIsometry` agrees with
`(tensorProductCarrierEquiv L₁ L₂).symm`. -/
@[simp]
theorem tensorProductCarrierIsometry_symm_apply (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (z : tensorProduct L₁ L₂) :
    (tensorProductCarrierIsometry L₁ L₂).symm z = (tensorProductCarrierEquiv L₁ L₂).symm z := by
  rfl

/-- The Gram matrix of `tensorProduct L₁ L₂` in `tensorProductBasis L₁ L₂ b₁ b₂` is the Kronecker
product of the Gram matrices of `L₁` in `b₁` and `L₂` in `b₂`. -/
@[simp]
theorem gramMatrix_tensorProductBasis (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) {ι₁ ι₂ : Type*}
    (b₁ : Basis ι₁ ℤ L₁) (b₂ : Basis ι₂ ℤ L₂) :
    (tensorProduct L₁ L₂).gramMatrix (tensorProductBasis L₁ L₂ b₁ b₂) =
      L₁.gramMatrix b₁ ⊗ₖ L₂.gramMatrix b₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  exact Int.cast_injective (α := ℚ) (by
    rw [intCast_gramMatrix_apply, Matrix.kronecker_apply, Int.cast_mul,
      intCast_gramMatrix_apply, intCast_gramMatrix_apply,
      coe_tensorProductBasis_apply, coe_tensorProductBasis_apply, tensorProduct_form_tmul])

/-- The signed Gram determinant of `tensorProduct L₁ L₂` in `tensorProductBasis L₁ L₂ b₁ b₂`
satisfies the Kronecker power law. -/
theorem gramDet_tensorProductBasis (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) {ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    (b₁ : Basis ι₁ ℤ L₁) (b₂ : Basis ι₂ ℤ L₂) :
    (tensorProduct L₁ L₂).gramDet (tensorProductBasis L₁ L₂ b₁ b₂) =
      L₁.gramDet b₁ ^ Fintype.card ι₂ * L₂.gramDet b₂ ^ Fintype.card ι₁ := by
  rw [gramDet_def, gramMatrix_tensorProductBasis, Matrix.det_kronecker, ← gramDet_def,
    ← gramDet_def]

/-- Rank multiplicativity: $\mathrm{rank}_{\mathbb{Z}}(L_1 \otimes L_2) = r_1 r_2$. -/
theorem finrank_tensorProduct (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) :
    Module.finrank ℤ (tensorProduct L₁ L₂) = Module.finrank ℤ L₁ * Module.finrank ℤ L₂ := by
  have := L₁.finiteDimensional
  have := L₂.finiteDimensional
  rw [(tensorProduct L₁ L₂).finrank_carrier, L₁.finrank_carrier, L₂.finrank_carrier,
    Module.finrank_tensorProduct]

/-- Signed determinant: $\det(L_1 \otimes L_2) = \det(L_1)^{r_2} \det(L_2)^{r_1}$. -/
@[simp, grind =]
theorem determinant_tensorProduct (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) :
    (tensorProduct L₁ L₂).determinant =
      L₁.determinant ^ Module.finrank ℤ L₂ * L₂.determinant ^ Module.finrank ℤ L₁ := by
  classical
  let b₁ := Module.Free.chooseBasis ℤ L₁
  let b₂ := Module.Free.chooseBasis ℤ L₂
  rw [(tensorProduct L₁ L₂).determinant_eq_gramDet (tensorProductBasis L₁ L₂ b₁ b₂),
    gramDet_tensorProductBasis, ← Module.finrank_eq_card_chooseBasisIndex,
    ← Module.finrank_eq_card_chooseBasisIndex, ← L₁.determinant_eq_gramDet b₁,
    ← L₂.determinant_eq_gramDet b₂]

/-- Nonnegative discriminant: $\mathrm{disc}(L_1 \otimes L_2) = \mathrm{disc}(L_1)^{r_2}
\mathrm{disc}(L_2)^{r_1}$. -/
@[simp, grind =]
theorem discriminant_tensorProduct (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) :
    (tensorProduct L₁ L₂).discriminant =
      L₁.discriminant ^ Module.finrank ℤ L₂ * L₂.discriminant ^ Module.finrank ℤ L₁ := by
  rw [discriminant_def, determinant_tensorProduct, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
    ← discriminant_def, ← discriminant_def]

/-! ### 2. Nondegeneracy, dual carrier, unimodularity, and propagation of evenness -/

/-- The tensor product of two nondegenerate integral lattices is nondegenerate. -/
instance instIsNondegenerateTensorProduct (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) [L₁.IsNondegenerate] [L₂.IsNondegenerate] :
    (tensorProduct L₁ L₂).IsNondegenerate :=
  ⟨(tensorProduct L₁ L₂).determinant_ne_zero_iff.mp <| by
    rw [determinant_tensorProduct]
    exact mul_ne_zero
      (pow_ne_zero _ (L₁.determinant_ne_zero_iff.mpr L₁.form_nondegenerate))
      (pow_ne_zero _ (L₂.determinant_ne_zero_iff.mpr L₂.form_nondegenerate))⟩

/-- When both factors have positive rank, `tensorProduct L₁ L₂` is nondegenerate if and only if
both `L₁` and `L₂` are nondegenerate. -/
theorem isNondegenerate_tensorProduct_iff {L₁ : TauCeti.IntegralLattice V₁}
    {L₂ : TauCeti.IntegralLattice V₂}
    (hr₁ : 0 < Module.finrank ℤ L₁) (hr₂ : 0 < Module.finrank ℤ L₂) :
    (tensorProduct L₁ L₂).IsNondegenerate ↔ L₁.IsNondegenerate ∧ L₂.IsNondegenerate := by
  refine ⟨fun ⟨hnd⟩ ↦ ?_, fun ⟨_, _⟩ ↦ instIsNondegenerateTensorProduct L₁ L₂⟩
  have hdet := (tensorProduct L₁ L₂).determinant_ne_zero_iff.mpr hnd
  rw [determinant_tensorProduct, mul_ne_zero_iff, pow_ne_zero_iff hr₂.ne',
    pow_ne_zero_iff hr₁.ne'] at hdet
  exact ⟨⟨L₁.determinant_ne_zero_iff.mp hdet.1⟩, ⟨L₂.determinant_ne_zero_iff.mp hdet.2⟩⟩

private theorem dualBasis_tmul {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {B₁ : LinearMap.BilinForm ℚ V₁} {B₂ : LinearMap.BilinForm ℚ V₂}
    (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate)
    (hBT : LinearMap.BilinForm.Nondegenerate (B₁.tmul B₂))
    (e₁ : Basis ι₁ ℚ V₁) (e₂ : Basis ι₂ ℚ V₂) :
    LinearMap.BilinForm.dualBasis (B₁.tmul B₂) hBT (e₁.tensorProduct e₂) =
      (B₁.dualBasis hB₁ e₁).tensorProduct (B₂.dualBasis hB₂ e₂) := by
  refine Basis.eq_of_apply_eq (congrFun ?_)
  rw [LinearMap.BilinForm.dualBasis_eq_iff]
  rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [Basis.tensorProduct_apply, Basis.tensorProduct_apply,
    LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul,
    B₁.apply_dualBasis_left hB₁ e₁, B₂.apply_dualBasis_left hB₂ e₂]
  by_cases h1 : j₁ = i₁ <;> by_cases h2 : j₂ = i₂ <;> simp [h1, h2]

/-- For nondegenerate integral lattices `L₁` and `L₂`, the dual carrier of `tensorProduct L₁ L₂`
inside `V₁ ⊗[ℚ] V₂` is the `ℤ`-submodule generated by pure dual tensors from `L₁.dualCarrier` and
`L₂.dualCarrier`. -/
theorem dualCarrier_tensorProduct (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) [L₁.IsNondegenerate] [L₂.IsNondegenerate] :
    (tensorProduct L₁ L₂).dualCarrier =
      Submodule.map₂ ((TensorProduct.mk ℚ V₁ V₂).restrictScalars₁₂ ℤ ℤ)
        L₁.dualCarrier L₂.dualCarrier := by
  classical
  let b₁ := Module.Free.chooseBasis ℤ L₁
  let b₂ := Module.Free.chooseBasis ℤ L₂
  let e₁ := b₁.extendOfIsFullLattice ℚ
  let e₂ := b₂.extendOfIsFullLattice ℚ
  have hdual_eq : (tensorProduct L₁ L₂).form.dualBasis
      (tensorProduct L₁ L₂).form_nondegenerate (e₁.tensorProduct e₂) =
        (L₁.form.dualBasis L₁.form_nondegenerate e₁).tensorProduct
          (L₂.form.dualBasis L₂.form_nondegenerate e₂) :=
    dualBasis_tmul L₁.form_nondegenerate L₂.form_nondegenerate
      (tensorProduct L₁ L₂).form_nondegenerate e₁ e₂
  change (tensorProduct L₁ L₂).form.dualSubmodule (tensorProduct L₁ L₂).carrier = _
  rw [tensorProduct_carrier_eq_span_tensorProduct L₁ L₂ b₁ b₂,
    (tensorProduct L₁ L₂).form.dualSubmodule_span_of_basis
      (tensorProduct L₁ L₂).form_nondegenerate (e₁.tensorProduct e₂), hdual_eq,
    L₁.dualCarrier_eq_span_dualBasis b₁, L₂.dualCarrier_eq_span_dualBasis b₂]
  exact (mapTwo_span_range_eq_span_range_tensorProduct
    (L₁.form.dualBasis L₁.form_nondegenerate e₁)
    (L₂.form.dualBasis L₂.form_nondegenerate e₂)).symm

/-- Explicit `ℤ`-span presentation of `(tensorProduct L₁ L₂).dualCarrier` over pure dual
tensors. -/
theorem dualCarrier_tensorProduct_eq_span (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) [L₁.IsNondegenerate] [L₂.IsNondegenerate] :
    (tensorProduct L₁ L₂).dualCarrier =
      Submodule.span ℤ
        {z | ∃ y₁ ∈ L₁.dualCarrier, ∃ y₂ ∈ L₂.dualCarrier, y₁ ⊗ₜ[ℚ] y₂ = z} :=
  (dualCarrier_tensorProduct L₁ L₂).trans (mapTwo_tmul_eq_span L₁.dualCarrier L₂.dualCarrier)

/-- Pure tensors of dual-carrier vectors belong to `(tensorProduct L₁ L₂).dualCarrier` without any
nondegeneracy assumption. -/
theorem tmul_mem_dualCarrier_tensorProduct {L₁ : TauCeti.IntegralLattice V₁}
    {L₂ : TauCeti.IntegralLattice V₂} {y₁ : V₁} {y₂ : V₂}
    (hy₁ : y₁ ∈ L₁.dualCarrier) (hy₂ : y₂ ∈ L₂.dualCarrier) :
    y₁ ⊗ₜ[ℚ] y₂ ∈ (tensorProduct L₁ L₂).dualCarrier :=
  tmul_mem_dualSubmodule_tmulSub hy₁ hy₂

/-- Canonical `ℤ`-linear equivalence
`L₁.dualCarrier ⊗[ℤ] L₂.dualCarrier ≃ₗ[ℤ] (tensorProduct L₁ L₂).dualCarrier` for nondegenerate
integral lattices. -/
noncomputable def tensorProductDualCarrierEquiv (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) [L₁.IsNondegenerate] [L₂.IsNondegenerate] :
    (L₁.dualCarrier ⊗[ℤ] L₂.dualCarrier) ≃ₗ[ℤ] (tensorProduct L₁ L₂).dualCarrier :=
  (submoduleTmulEquiv L₁.dualCarrier L₂.dualCarrier).trans
    (LinearEquiv.ofEq _ _ (dualCarrier_tensorProduct L₁ L₂).symm)

/-- Ambient evaluation of `tensorProductDualCarrierEquiv` on a pure tensor of dual vectors. -/
@[simp, grind =]
theorem coe_tensorProductDualCarrierEquiv_tmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) [L₁.IsNondegenerate] [L₂.IsNondegenerate]
    (y₁ : L₁.dualCarrier) (y₂ : L₂.dualCarrier) :
    (tensorProductDualCarrierEquiv L₁ L₂ (y₁ ⊗ₜ[ℤ] y₂) : V₁ ⊗[ℚ] V₂) =
      (y₁ : V₁) ⊗ₜ[ℚ] (y₂ : V₂) := by
  rw [tensorProductDualCarrierEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    coe_submoduleTmulEquiv_tmul]

/-- The tensor product of two unimodular integral lattices is unimodular. -/
theorem IsUnimodular.tensorProduct {L₁ : TauCeti.IntegralLattice V₁}
    {L₂ : TauCeti.IntegralLattice V₂} (h₁ : L₁.IsUnimodular) (h₂ : L₂.IsUnimodular) :
    (tensorProduct L₁ L₂).IsUnimodular := by
  rw [isUnimodular_iff_discriminant_eq_one] at h₁ h₂ ⊢
  rw [discriminant_tensorProduct, h₁, h₂, one_pow, one_pow, mul_one]

/-- When both factors have positive rank, `tensorProduct L₁ L₂` is unimodular if and only if both
`L₁` and `L₂` are unimodular. -/
theorem isUnimodular_tensorProduct_iff {L₁ : TauCeti.IntegralLattice V₁}
    {L₂ : TauCeti.IntegralLattice V₂}
    (hr₁ : 0 < Module.finrank ℤ L₁) (hr₂ : 0 < Module.finrank ℤ L₂) :
    (tensorProduct L₁ L₂).IsUnimodular ↔ L₁.IsUnimodular ∧ L₂.IsUnimodular := by
  rw [isUnimodular_iff_discriminant_eq_one, isUnimodular_iff_discriminant_eq_one,
    isUnimodular_iff_discriminant_eq_one, discriminant_tensorProduct, mul_eq_one,
    Nat.pow_eq_one, Nat.pow_eq_one]
  exact and_congr ⟨fun h ↦ h.resolve_right hr₂.ne', Or.inl⟩
    ⟨fun h ↦ h.resolve_right hr₁.ne', Or.inl⟩

/-- Propagation of evenness: if either `L₁` is even or `L₂` is even, then `tensorProduct L₁ L₂` is
even (even when the other factor is odd). -/
theorem isEven_tensorProduct {L₁ : TauCeti.IntegralLattice V₁} {L₂ : TauCeti.IntegralLattice V₂}
    (h : L₁.IsEven ∨ L₂.IsEven) : (tensorProduct L₁ L₂).IsEven := by
  let b₁ := Module.Free.chooseBasis ℤ L₁
  let b₂ := Module.Free.chooseBasis ℤ L₂
  rw [isEven_iff_basis _ (tensorProductBasis L₁ L₂ b₁ b₂)]
  rintro ⟨i₁, i₂⟩
  rw [tensorProductBasis_apply, integralNorm_tensorProductTmul]
  exact h.elim (fun h₁ ↦ ((L₁.isEven_iff_basis b₁).mp h₁ i₁).mul_right _)
    (fun h₂ ↦ ((L₂.isEven_iff_basis b₂).mp h₂ i₂).mul_left _)

/-- Left evenness propagates to `tensorProduct L₁ L₂`. -/
theorem IsEven.tensorProduct_left {L₁ : TauCeti.IntegralLattice V₁} (h₁ : L₁.IsEven)
    (L₂ : TauCeti.IntegralLattice V₂) : (tensorProduct L₁ L₂).IsEven :=
  isEven_tensorProduct (Or.inl h₁)

/-- Right evenness propagates to `tensorProduct L₁ L₂`. -/
theorem IsEven.tensorProduct_right (L₁ : TauCeti.IntegralLattice V₁)
    {L₂ : TauCeti.IntegralLattice V₂} (h₂ : L₂.IsEven) : (tensorProduct L₁ L₂).IsEven :=
  isEven_tensorProduct (Or.inr h₂)

end CarrierAndInvariants

section ParityWitnesses

private theorem not_isEven_unitLattice_tensorProduct_self {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬ (tensorProduct (unitLattice ι) (unitLattice ι)).IsEven := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro h
  have hb := (isEven_iff_basis _
    (tensorProductBasis (unitLattice ι) (unitLattice ι)
      (unitLatticeBasis ι) (unitLatticeBasis ι))).mp h (i, i)
  rw [tensorProductBasis_apply, integralNorm_tensorProductTmul, integralNorm_apply,
    ← gramMatrix_apply, gramMatrix_unitLatticeBasis, Matrix.one_apply_eq, mul_one] at hb
  obtain ⟨k, hk⟩ := hb
  omega

/-- Concrete parity propagation: `tensorProduct (unitLattice (Fin 2)) a1` is even while
`unitLattice (Fin 2)` is odd. -/
theorem isEven_unitLattice_fin_two_tensorProduct_a1 :
    (tensorProduct (unitLattice (Fin 2)) a1).IsEven ∧ ¬ (unitLattice (Fin 2)).IsEven :=
  ⟨IsEven.tensorProduct_right (unitLattice (Fin 2)) isEven_a1, not_isEven_unitLattice (Fin 2)⟩

/-- Rank-one parity propagation: `tensorProduct (unitLattice (Fin 1)) a1` is even while
`unitLattice (Fin 1)` is odd. -/
theorem isEven_unitLattice_fin_one_tensorProduct_a1 :
    (tensorProduct (unitLattice (Fin 1)) a1).IsEven ∧ ¬ (unitLattice (Fin 1)).IsEven :=
  ⟨IsEven.tensorProduct_right (unitLattice (Fin 1)) isEven_a1, not_isEven_unitLattice (Fin 1)⟩

/-- Concrete non-evenness: `unitLattice (Fin 2)` tensor square is odd. -/
theorem not_isEven_unitLattice_fin_two_tensorProduct_self :
    ¬ (tensorProduct (unitLattice (Fin 2)) (unitLattice (Fin 2))).IsEven :=
  not_isEven_unitLattice_tensorProduct_self

/-- Rank-one non-evenness: `unitLattice (Fin 1)` tensor square is odd. -/
theorem not_isEven_unitLattice_fin_one_tensorProduct_self :
    ¬ (tensorProduct (unitLattice (Fin 1)) (unitLattice (Fin 1))).IsEven :=
  not_isEven_unitLattice_tensorProduct_self

end ParityWitnesses

/-! ### 3. Inertia, signature, and definiteness of tensor-product lattices -/

section InertiaAndDefiniteness

variable {V₁ : Type u₁} {V₂ : Type u₂}
  [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]

private theorem toQuadraticMap_tmul {B₁ : LinearMap.BilinForm ℚ V₁}
    {B₂ : LinearMap.BilinForm ℚ V₂} (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) :
    LinearMap.BilinMap.toQuadraticMap (B₁.tmul B₂) =
      QuadraticForm.tmul B₁.toQuadraticMap B₂.toQuadraticMap := by
  refine (QuadraticMap.associated_rightInverse ℚ).injective ?_
  rw [QuadraticForm.associated_tmul,
    QuadraticMap.associated_left_inverse ℚ (fun x y ↦ hB₁.eq x y),
    QuadraticMap.associated_left_inverse ℚ (fun x y ↦ hB₂.eq x y),
    QuadraticMap.associated_left_inverse ℚ
      (fun x y ↦ ((LinearMap.BilinForm.isSymm_iff.mp hB₁).tmul
        (LinearMap.BilinForm.isSymm_iff.mp hB₂)).eq x y)]

/-- The ambient rational norm form of `tensorProduct L₁ L₂` is the quadratic tensor product of
`L₁.norm` and `L₂.norm`. -/
theorem norm_tensorProduct_eq_tmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) :
    (tensorProduct L₁ L₂).norm = QuadraticForm.tmul L₁.norm L₂.norm := by
  rw [norm_def, norm_def, norm_def, tensorProduct_form]
  exact toQuadraticMap_tmul L₁.isSymm L₂.isSymm

private noncomputable def weightedSumSquaresTmulEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (w₁ : ι₁ → ℚ) (w₂ : ι₂ → ℚ) :
    (QuadraticForm.tmul (QuadraticMap.weightedSumSquares ℚ w₁)
      (QuadraticMap.weightedSumSquares ℚ w₂)).IsometryEquiv
        (QuadraticMap.weightedSumSquares ℚ fun p : ι₁ × ι₂ ↦ w₁ p.1 * w₂ p.2) where
  toLinearEquiv := ((Pi.basisFun ℚ ι₁).tensorProduct (Pi.basisFun ℚ ι₂)).equivFun
  map_app' z := by
    classical
    let b := (Pi.basisFun ℚ ι₁).tensorProduct (Pi.basisFun ℚ ι₂)
    suffices h : (QuadraticMap.weightedSumSquares ℚ fun p : ι₁ × ι₂ ↦ w₁ p.1 * w₂ p.2).comp
        b.equivFun.toLinearMap = QuadraticForm.tmul (QuadraticMap.weightedSumSquares ℚ w₁)
          (QuadraticMap.weightedSumSquares ℚ w₂) from congr($h z)
    refine (QuadraticMap.associated_rightInverse ℚ).injective (LinearMap.BilinForm.ext_basis b ?_)
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have hb (p k : ι₁ × ι₂) : b.equivFun (b p) k = if p = k then 1 else 0 := by
      rw [Basis.equivFun_apply, Basis.repr_self, Finsupp.single_apply]
    rw [QuadraticMap.associated_comp, QuadraticForm.associated_tmul, LinearMap.compl₁₂_apply,
      LinearEquiv.coe_coe, QuadraticMap.coe_associatedHom,
      QuadraticMap.associated_weightedSumSquares]
    simp_rw [hb]
    rw [Basis.tensorProduct_apply, Basis.tensorProduct_apply,
      LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul,
      QuadraticMap.associated_weightedSumSquares, QuadraticMap.associated_weightedSumSquares]
    simp only [Pi.basisFun_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Prod.mk.injEq]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2, eq_comm, mul_comm]

private theorem ncard_mul_pos {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (w₁ : ι₁ → ℚ) (w₂ : ι₂ → ℚ) :
    {p : ι₁ × ι₂ | 0 < w₁ p.1 * w₂ p.2}.ncard =
      {i | 0 < w₁ i}.ncard * {j | 0 < w₂ j}.ncard +
        {i | w₁ i < 0}.ncard * {j | w₂ j < 0}.ncard := by
  have hset : {p : ι₁ × ι₂ | 0 < w₁ p.1 * w₂ p.2} =
      ({i | 0 < w₁ i} ×ˢ {j | 0 < w₂ j}) ∪ ({i | w₁ i < 0} ×ˢ {j | w₂ j < 0}) := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, mul_pos_iff]
  have hdisj : Disjoint ({i | 0 < w₁ i} ×ˢ {j | 0 < w₂ j}) ({i | w₁ i < 0} ×ˢ {j | w₂ j < 0}) :=
    Set.disjoint_left.mpr fun ⟨i, _⟩ ⟨hi1, _⟩ ⟨hi2, _⟩ ↦ lt_asymm (a := 0) (b := w₁ i) hi1 hi2
  rw [hset, Set.ncard_union_eq hdisj, Set.ncard_prod, Set.ncard_prod]

private theorem ncard_mul_neg {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (w₁ : ι₁ → ℚ) (w₂ : ι₂ → ℚ) :
    {p : ι₁ × ι₂ | w₁ p.1 * w₂ p.2 < 0}.ncard =
      {i | 0 < w₁ i}.ncard * {j | w₂ j < 0}.ncard +
        {i | w₁ i < 0}.ncard * {j | 0 < w₂ j}.ncard := by
  have hset : {p : ι₁ × ι₂ | w₁ p.1 * w₂ p.2 < 0} =
      ({i | 0 < w₁ i} ×ˢ {j | w₂ j < 0}) ∪ ({i | w₁ i < 0} ×ˢ {j | 0 < w₂ j}) := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, mul_neg_iff]
  have hdisj : Disjoint ({i | 0 < w₁ i} ×ˢ {j | w₂ j < 0}) ({i | w₁ i < 0} ×ˢ {j | 0 < w₂ j}) :=
    Set.disjoint_left.mpr fun ⟨i, _⟩ ⟨hi1, _⟩ ⟨hi2, _⟩ ↦ lt_asymm (a := 0) (b := w₁ i) hi1 hi2
  rw [hset, Set.ncard_union_eq hdisj, Set.ncard_prod, Set.ncard_prod]

private theorem exists_equiv_weightedSumSquares_tensorProduct
    (L₁ : TauCeti.IntegralLattice V₁) (L₂ : TauCeti.IntegralLattice V₂) :
    ∃ (w₁ : Fin (Module.finrank ℚ V₁) → ℚ) (w₂ : Fin (Module.finrank ℚ V₂) → ℚ),
      L₁.form.toQuadraticMap.Equivalent (QuadraticMap.weightedSumSquares ℚ w₁) ∧
      L₂.form.toQuadraticMap.Equivalent (QuadraticMap.weightedSumSquares ℚ w₂) ∧
      (tensorProduct L₁ L₂).form.toQuadraticMap.Equivalent
        (QuadraticMap.weightedSumSquares ℚ
          fun p : Fin (Module.finrank ℚ V₁) × Fin (Module.finrank ℚ V₂) ↦ w₁ p.1 * w₂ p.2) := by
  have := L₁.finiteDimensional
  have := L₂.finiteDimensional
  obtain ⟨w₁, ⟨e₁⟩⟩ := QuadraticForm.equivalent_weightedSumSquares L₁.form.toQuadraticMap
  obtain ⟨w₂, ⟨e₂⟩⟩ := QuadraticForm.equivalent_weightedSumSquares L₂.form.toQuadraticMap
  refine ⟨w₁, w₂, ⟨e₁⟩, ⟨e₂⟩, ?_⟩
  rw [tensorProduct_form, toQuadraticMap_tmul L₁.isSymm L₂.isSymm]
  exact ⟨(e₁.tmul e₂).trans (weightedSumSquaresTmulEquiv w₁ w₂)⟩

/-- Positive inertia index: $\mathrm{sigPos}(L_1 \otimes L_2) = p_1 p_2 + n_1 n_2$. -/
@[simp, grind =]
theorem sigPos_tensorProduct (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) :
    (tensorProduct L₁ L₂).sigPos = L₁.sigPos * L₂.sigPos + L₁.sigNeg * L₂.sigNeg := by
  obtain ⟨_, _, h₁, h₂, hT⟩ := exists_equiv_weightedSumSquares_tensorProduct L₁ L₂
  change _root_.sigPos (tensorProduct L₁ L₂).form.toQuadraticMap =
    _root_.sigPos L₁.form.toQuadraticMap * _root_.sigPos L₂.form.toQuadraticMap +
      _root_.sigNeg L₁.form.toQuadraticMap * _root_.sigNeg L₂.form.toQuadraticMap
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hT, ncard_mul_pos,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares h₁,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares h₂,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares h₁,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares h₂]

/-- Negative inertia index: $\mathrm{sigNeg}(L_1 \otimes L_2) = p_1 n_2 + n_1 p_2$. -/
@[simp, grind =]
theorem sigNeg_tensorProduct (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) :
    (tensorProduct L₁ L₂).sigNeg = L₁.sigPos * L₂.sigNeg + L₁.sigNeg * L₂.sigPos := by
  obtain ⟨_, _, h₁, h₂, hT⟩ := exists_equiv_weightedSumSquares_tensorProduct L₁ L₂
  change _root_.sigNeg (tensorProduct L₁ L₂).form.toQuadraticMap =
    _root_.sigPos L₁.form.toQuadraticMap * _root_.sigNeg L₂.form.toQuadraticMap +
      _root_.sigNeg L₁.form.toQuadraticMap * _root_.sigPos L₂.form.toQuadraticMap
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hT, ncard_mul_neg,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares h₁,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares h₂,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares h₁,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares h₂]

/-- Nullity: $\mathrm{sigNull}(L_1 \otimes L_2) = z_1 r_2 + r_1 z_2 - z_1 z_2$. -/
theorem sigNull_tensorProduct (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) :
    (tensorProduct L₁ L₂).sigNull =
      L₁.sigNull * Module.finrank ℤ L₂ + Module.finrank ℤ L₁ * L₂.sigNull -
        L₁.sigNull * L₂.sigNull := by
  have hT := (tensorProduct L₁ L₂).signature_sum_eq_finrank
  have h₁ := L₁.signature_sum_eq_finrank
  have h₂ := L₂.signature_sum_eq_finrank
  rw [← (tensorProduct L₁ L₂).finrank_carrier, finrank_tensorProduct,
    sigPos_tensorProduct, sigNeg_tensorProduct] at hT
  rw [← L₁.finrank_carrier] at h₁
  rw [← L₂.finrank_carrier] at h₂
  rw [← h₁, ← h₂] at hT ⊢
  have hexp : (L₁.sigPos + L₁.sigNull + L₁.sigNeg) * (L₂.sigPos + L₂.sigNull + L₂.sigNeg) +
      L₁.sigNull * L₂.sigNull = (L₁.sigPos * L₂.sigPos + L₁.sigNeg * L₂.sigNeg) +
        (L₁.sigPos * L₂.sigNeg + L₁.sigNeg * L₂.sigPos) +
        L₁.sigNull * (L₂.sigPos + L₂.sigNull + L₂.sigNeg) +
        (L₁.sigPos + L₁.sigNull + L₁.sigNeg) * L₂.sigNull := by ring
  omega

/-- The tensor product of two positive-definite integral lattices is positive definite. -/
theorem IsPosDef.tensorProduct {L₁ : TauCeti.IntegralLattice V₁}
    {L₂ : TauCeti.IntegralLattice V₂} (h₁ : L₁.IsPosDef) (h₂ : L₂.IsPosDef) :
    (IntegralLattice.tensorProduct L₁ L₂).IsPosDef := by
  obtain ⟨hz₁, hn₁⟩ := L₁.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero.mp h₁
  obtain ⟨hz₂, hn₂⟩ := L₂.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero.mp h₂
  rw [(IntegralLattice.tensorProduct L₁ L₂).isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero,
    sigNull_tensorProduct, sigNeg_tensorProduct, hz₁, hz₂, hn₁, hn₂]
  simp

/-- The tensor product of two negative-definite integral lattices is positive definite. -/
theorem IsNegDef.tensorProduct_isPosDef {L₁ : TauCeti.IntegralLattice V₁}
    {L₂ : TauCeti.IntegralLattice V₂} (h₁ : L₁.IsNegDef) (h₂ : L₂.IsNegDef) :
    (tensorProduct L₁ L₂).IsPosDef := by
  obtain ⟨hp₁, hz₁⟩ := L₁.isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero.mp h₁
  obtain ⟨hp₂, hz₂⟩ := L₂.isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero.mp h₂
  rw [(tensorProduct L₁ L₂).isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero,
    sigNull_tensorProduct, sigNeg_tensorProduct, hp₁, hp₂, hz₁, hz₂]
  simp

/-- Positive-definite tensor negative-definite is negative definite. -/
theorem IsPosDef.tensorProduct_isNegDef {L₁ : TauCeti.IntegralLattice V₁}
    {L₂ : TauCeti.IntegralLattice V₂} (h₁ : L₁.IsPosDef) (h₂ : L₂.IsNegDef) :
    (IntegralLattice.tensorProduct L₁ L₂).IsNegDef := by
  obtain ⟨hz₁, hn₁⟩ := L₁.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero.mp h₁
  obtain ⟨hp₂, hz₂⟩ := L₂.isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero.mp h₂
  rw [(IntegralLattice.tensorProduct L₁ L₂).isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero,
    sigPos_tensorProduct, sigNull_tensorProduct, hz₁, hn₁, hp₂, hz₂]
  simp

/-- Negative-definite tensor positive-definite is negative definite. -/
theorem IsNegDef.tensorProduct_isPosDef_left {L₁ : TauCeti.IntegralLattice V₁}
    {L₂ : TauCeti.IntegralLattice V₂} (h₁ : L₁.IsNegDef) (h₂ : L₂.IsPosDef) :
    (tensorProduct L₁ L₂).IsNegDef := by
  obtain ⟨hp₁, hz₁⟩ := L₁.isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero.mp h₁
  obtain ⟨hz₂, hn₂⟩ := L₂.isPosDef_iff_sigNull_eq_zero_and_sigNeg_eq_zero.mp h₂
  rw [(tensorProduct L₁ L₂).isNegDef_iff_sigPos_eq_zero_and_sigNull_eq_zero,
    sigPos_tensorProduct, sigNull_tensorProduct, hp₁, hz₁, hz₂, hn₂]
  simp

end InertiaAndDefiniteness

/-! ### 4. Monoidal lattice isometries -/

section MonoidalIsometries

variable {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃} {W₁ : Type w₁} {W₂ : Type w₂} {V : Type u₁}
  [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
  [AddCommGroup V₃] [Module ℚ V₃] [AddCommGroup W₁] [Module ℚ W₁]
  [AddCommGroup W₂] [Module ℚ W₂] [AddCommGroup V] [Module ℚ V]

private theorem mapTwo_tmul_map_congr (e₁ : V₁ ≃ₗ[ℚ] W₁) (e₂ : V₂ ≃ₗ[ℚ] W₂)
    (S₁ : Submodule ℤ V₁) (S₂ : Submodule ℤ V₂) :
    (tmulSub S₁ S₂).map ((TensorProduct.congr e₁ e₂).restrictScalars ℤ).toLinearMap =
      tmulSub (S₁.map (e₁.restrictScalars ℤ).toLinearMap)
        (S₂.map (e₂.restrictScalars ℤ).toLinearMap) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr <| Submodule.map₂_le.mpr fun _ hx₁ _ hx₂ ↦
    mem_tmulSub (Submodule.mem_map_of_mem hx₁) (Submodule.mem_map_of_mem hx₂)) ?_
  rw [Submodule.map₂_le]
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
  exact ⟨x₁ ⊗ₜ[ℚ] x₂, mem_tmulSub hx₁ hx₂, rfl⟩

private theorem mapTwo_tmul_comm (S₁ : Submodule ℤ V₁) (S₂ : Submodule ℤ V₂) :
    (tmulSub S₁ S₂).map ((TensorProduct.comm ℚ V₁ V₂).restrictScalars ℤ).toLinearMap =
      tmulSub S₂ S₁ :=
  le_antisymm (Submodule.map_le_iff_le_comap.mpr <| Submodule.map₂_le.mpr fun _ hx₁ _ hx₂ ↦
    mem_tmulSub hx₂ hx₁) (Submodule.map₂_le.mpr fun x₂ hx₂ x₁ hx₁ ↦
      ⟨x₁ ⊗ₜ[ℚ] x₂, mem_tmulSub hx₁ hx₂, rfl⟩)

private theorem mapTwo_tmul_assoc (S₁ : Submodule ℤ V₁) (S₂ : Submodule ℤ V₂)
    (S₃ : Submodule ℤ V₃) :
    (tmulSub (tmulSub S₁ S₂) S₃).map
        ((TensorProduct.assoc ℚ V₁ V₂ V₃).restrictScalars ℤ).toLinearMap =
      tmulSub S₁ (tmulSub S₂ S₃) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.map₂_le]
    intro z₁₂ hz₁₂ x₃ hx₃
    have hle : tmulSub S₁ S₂ ≤ (tmulSub S₁ (tmulSub S₂ S₃)).comap
        ((((TensorProduct.assoc ℚ V₁ V₂ V₃).restrictScalars ℤ).toLinearMap).comp
          (((TensorProduct.mk ℚ (V₁ ⊗[ℚ] V₂) V₃).restrictScalars₁₂ ℤ ℤ).flip x₃)) :=
      Submodule.map₂_le.mpr fun _ hx₁ _ hx₂ ↦ mem_tmulSub hx₁ (mem_tmulSub hx₂ hx₃)
    exact hle hz₁₂
  · rw [Submodule.map₂_le]
    intro x₁ hx₁ z₂₃ hz₂₃
    have hle : tmulSub S₂ S₃ ≤ ((tmulSub (tmulSub S₁ S₂) S₃).map
        ((TensorProduct.assoc ℚ V₁ V₂ V₃).restrictScalars ℤ).toLinearMap).comap
          ((TensorProduct.mk ℚ V₁ (V₂ ⊗[ℚ] V₃)).restrictScalars₁₂ ℤ ℤ x₁) :=
      Submodule.map₂_le.mpr fun x₂ hx₂ x₃ hx₃ ↦
        ⟨(x₁ ⊗ₜ[ℚ] x₂) ⊗ₜ[ℚ] x₃, mem_tmulSub (mem_tmulSub hx₁ hx₂) hx₃, rfl⟩
    exact hle hz₂₃

private theorem mapTwo_tmul_prod (S₁ : Submodule ℤ V₁) (S₂ : Submodule ℤ V₂) (S₃ : Submodule ℤ V₃) :
    (tmulSub S₁ (S₂.prod S₃)).map
        ((TensorProduct.prodRight ℚ ℚ V₁ V₂ V₃).restrictScalars ℤ).toLinearMap =
      (tmulSub S₁ S₂).prod (tmulSub S₁ S₃) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr <| Submodule.map₂_le.mpr
    fun _ hx₁ ⟨_, _⟩ ⟨hx₂, hx₃⟩ ↦ ⟨mem_tmulSub hx₁ hx₂, mem_tmulSub hx₁ hx₃⟩) ?_
  rintro ⟨z₁₂, z₁₃⟩ ⟨hz₁₂, hz₁₃⟩
  have h₁ : tmulSub S₁ S₂ ≤ ((tmulSub S₁ (S₂.prod S₃)).map
      ((TensorProduct.prodRight ℚ ℚ V₁ V₂ V₃).restrictScalars ℤ).toLinearMap).comap
        (LinearMap.inl ℤ (V₁ ⊗[ℚ] V₂) (V₁ ⊗[ℚ] V₃)) :=
    Submodule.map₂_le.mpr fun x₁ hx₁ x₂ hx₂ ↦ ⟨x₁ ⊗ₜ[ℚ] (x₂, 0),
      mem_tmulSub hx₁ ⟨hx₂, S₃.zero_mem⟩, by simp [TensorProduct.prodRight_tmul]⟩
  have h₂ : tmulSub S₁ S₃ ≤ ((tmulSub S₁ (S₂.prod S₃)).map
      ((TensorProduct.prodRight ℚ ℚ V₁ V₂ V₃).restrictScalars ℤ).toLinearMap).comap
        (LinearMap.inr ℤ (V₁ ⊗[ℚ] V₂) (V₁ ⊗[ℚ] V₃)) :=
    Submodule.map₂_le.mpr fun x₁ hx₁ x₃ hx₃ ↦ ⟨x₁ ⊗ₜ[ℚ] (0, x₃),
      mem_tmulSub hx₁ ⟨S₂.zero_mem, hx₃⟩, by simp [TensorProduct.prodRight_tmul]⟩
  simpa using Submodule.add_mem _ (Submodule.mem_comap.mp (h₁ hz₁₂))
    (Submodule.mem_comap.mp (h₂ hz₁₃))

private theorem mapTwo_tmul_rankOne (a : ℤ) (S : Submodule ℤ V) :
    (tmulSub (rankOne a).carrier S).map ((TensorProduct.lid ℚ V).restrictScalars ℤ).toLinearMap =
      S := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr <| Submodule.map₂_le.mpr fun r hr x hx ↦ ?_)
    fun x hx ↦ ⟨(1 : ℚ) ⊗ₜ[ℚ] x, mem_tmulSub ((mem_rankOne_carrier_iff a 1).mpr ⟨1, Int.cast_one⟩)
      hx, (TensorProduct.lid_tmul x 1).trans (one_smul ℚ x)⟩
  obtain ⟨z, rfl⟩ := (mem_rankOne_carrier_iff a r).mp hr
  change TensorProduct.lid ℚ V ((z : ℚ) ⊗ₜ[ℚ] x) ∈ S
  rw [TensorProduct.lid_tmul, Int.cast_smul_eq_zsmul]
  exact S.smul_mem z hx

namespace Isometry

open TauCeti.IntegralLattice.Isometry

attribute [local ext] TensorProduct.ext in
/-- Tensor product $e_1 \otimes e_2 \in \mathrm{Isom}(L_1 \otimes L_2, M_1 \otimes M_2)$. -/
def tensorProduct {L₁ : TauCeti.IntegralLattice V₁} {M₁ : TauCeti.IntegralLattice W₁}
    {L₂ : TauCeti.IntegralLattice V₂} {M₂ : TauCeti.IntegralLattice W₂}
    (e₁ : TauCeti.IntegralLattice.Isometry L₁ M₁) (e₂ : TauCeti.IntegralLattice.Isometry L₂ M₂) :
    TauCeti.IntegralLattice.Isometry (IntegralLattice.tensorProduct L₁ L₂)
      (IntegralLattice.tensorProduct M₁ M₂) where
  toIsometryEquiv :=
    { toLinearEquiv := TensorProduct.congr (e₁ : V₁ ≃ₗ[ℚ] W₁) (e₂ : V₂ ≃ₗ[ℚ] W₂)
      map_app' := fun x y ↦ by
        let φ := (TensorProduct.congr (e₁ : V₁ ≃ₗ[ℚ] W₁) (e₂ : V₂ ≃ₗ[ℚ] W₂)).toLinearMap
        exact LinearMap.BilinForm.congr_fun
          (by ext; simp [φ, e₁.map_app, e₂.map_app] :
            (IntegralLattice.tensorProduct M₁ M₂).form.comp φ φ =
              (IntegralLattice.tensorProduct L₁ L₂).form) x y }
  map_carrier := by
    rw [tensorProduct_carrier, tensorProduct_carrier,
      mapTwo_tmul_map_congr (e₁ : V₁ ≃ₗ[ℚ] W₁) (e₂ : V₂ ≃ₗ[ℚ] W₂), e₁.map_carrier, e₂.map_carrier]

/-- Action of `Isometry.tensorProduct e₁ e₂` on a pure tensor. -/
@[simp, grind =]
theorem tensorProduct_tmul {L₁ : TauCeti.IntegralLattice V₁}
    {M₁ : TauCeti.IntegralLattice W₁} {L₂ : TauCeti.IntegralLattice V₂}
    {M₂ : TauCeti.IntegralLattice W₂}
    (e₁ : TauCeti.IntegralLattice.Isometry L₁ M₁) (e₂ : TauCeti.IntegralLattice.Isometry L₂ M₂)
    (x₁ : V₁) (x₂ : V₂) :
    tensorProduct e₁ e₂ (x₁ ⊗ₜ[ℚ] x₂) = e₁ x₁ ⊗ₜ[ℚ] e₂ x₂ := by
  rfl

/-- Functoriality on identity lattice isometries. -/
@[simp]
theorem tensorProduct_refl (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) :
    tensorProduct (TauCeti.IntegralLattice.Isometry.refl L₁)
        (TauCeti.IntegralLattice.Isometry.refl L₂) =
      TauCeti.IntegralLattice.Isometry.refl (IntegralLattice.tensorProduct L₁ L₂) := by
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul x₁ x₂ => simp only [tensorProduct_tmul, refl_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Functoriality on inverse lattice isometries. -/
@[simp]
theorem tensorProduct_symm {L₁ : TauCeti.IntegralLattice V₁}
    {M₁ : TauCeti.IntegralLattice W₁} {L₂ : TauCeti.IntegralLattice V₂}
    {M₂ : TauCeti.IntegralLattice W₂}
    (e₁ : TauCeti.IntegralLattice.Isometry L₁ M₁) (e₂ : TauCeti.IntegralLattice.Isometry L₂ M₂) :
    (tensorProduct e₁ e₂).symm = tensorProduct e₁.symm e₂.symm := by
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul y₁ y₂ =>
    apply EquivLike.injective (tensorProduct e₁ e₂)
    rw [(tensorProduct e₁ e₂).apply_symm_apply, tensorProduct_tmul e₁.symm e₂.symm,
      tensorProduct_tmul e₁ e₂, e₁.apply_symm_apply, e₂.apply_symm_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Functoriality on composition of lattice isometries. -/
@[simp]
theorem tensorProduct_trans {U₁ : Type*} {U₂ : Type*}
    [AddCommGroup U₁] [Module ℚ U₁] [AddCommGroup U₂] [Module ℚ U₂]
    {L₁ : TauCeti.IntegralLattice V₁} {M₁ : TauCeti.IntegralLattice W₁}
    {N₁ : TauCeti.IntegralLattice U₁} {L₂ : TauCeti.IntegralLattice V₂}
    {M₂ : TauCeti.IntegralLattice W₂} {N₂ : TauCeti.IntegralLattice U₂}
    (e₁ : TauCeti.IntegralLattice.Isometry L₁ M₁) (e₂ : TauCeti.IntegralLattice.Isometry L₂ M₂)
    (f₁ : TauCeti.IntegralLattice.Isometry M₁ N₁) (f₂ : TauCeti.IntegralLattice.Isometry M₂ N₂) :
    (tensorProduct e₁ e₂).trans (tensorProduct f₁ f₂) =
      tensorProduct (e₁.trans f₁) (e₂.trans f₂) := by
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul x₁ x₂ => simp only [trans_apply, tensorProduct_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

attribute [local ext] TensorProduct.ext in
/-- Symmetry (braiding) lattice isometry $L_1 \otimes L_2 \simeq L_2 \otimes L_1$. -/
def tensorProductComm (L₁ : TauCeti.IntegralLattice V₁) (L₂ : TauCeti.IntegralLattice V₂) :
    TauCeti.IntegralLattice.Isometry (IntegralLattice.tensorProduct L₁ L₂)
      (IntegralLattice.tensorProduct L₂ L₁) where
  toIsometryEquiv :=
    { toLinearEquiv := TensorProduct.comm ℚ V₁ V₂
      map_app' := fun x y ↦ by
        let φ := (TensorProduct.comm ℚ V₁ V₂).toLinearMap
        exact LinearMap.BilinForm.congr_fun
          (by ext; simp [φ, mul_comm] :
            (IntegralLattice.tensorProduct L₂ L₁).form.comp φ φ =
              (IntegralLattice.tensorProduct L₁ L₂).form) x y }
  map_carrier := by
    rw [tensorProduct_carrier, tensorProduct_carrier]
    exact mapTwo_tmul_comm L₁.carrier L₂.carrier

/-- Action of `Isometry.tensorProductComm` on a pure tensor. -/
@[simp, grind =]
theorem tensorProductComm_tmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (x₁ : V₁) (x₂ : V₂) :
    tensorProductComm L₁ L₂ (x₁ ⊗ₜ[ℚ] x₂) = x₂ ⊗ₜ[ℚ] x₁ := by
  rfl

/-- Inverse of `Isometry.tensorProductComm L₁ L₂` is `Isometry.tensorProductComm L₂ L₁`. -/
@[simp]
theorem tensorProductComm_symm (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) :
    (tensorProductComm L₁ L₂).symm = tensorProductComm L₂ L₁ := by
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul x₂ x₁ =>
    apply EquivLike.injective (tensorProductComm L₁ L₂)
    rw [apply_symm_apply, tensorProductComm_tmul, tensorProductComm_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

attribute [local ext] TensorProduct.ext in
/-- Associativity isometry $(L_1 \otimes L_2) \otimes L_3 \simeq L_1 \otimes (L_2 \otimes L_3)$. -/
def tensorProductAssoc (L₁ : TauCeti.IntegralLattice V₁) (L₂ : TauCeti.IntegralLattice V₂)
    (L₃ : TauCeti.IntegralLattice V₃) :
    TauCeti.IntegralLattice.Isometry
      (IntegralLattice.tensorProduct (IntegralLattice.tensorProduct L₁ L₂) L₃)
      (IntegralLattice.tensorProduct L₁ (IntegralLattice.tensorProduct L₂ L₃)) where
  toIsometryEquiv :=
    { toLinearEquiv := TensorProduct.assoc ℚ V₁ V₂ V₃
      map_app' := fun x y ↦ by
        let φ := (TensorProduct.assoc ℚ V₁ V₂ V₃).toLinearMap
        exact LinearMap.BilinForm.congr_fun
          (by ext; simp [φ, mul_assoc] :
            (IntegralLattice.tensorProduct L₁ (IntegralLattice.tensorProduct L₂ L₃)).form.comp φ φ =
              (IntegralLattice.tensorProduct (IntegralLattice.tensorProduct L₁ L₂) L₃).form) x y }
  map_carrier := by
    rw [tensorProduct_carrier, tensorProduct_carrier, tensorProduct_carrier, tensorProduct_carrier]
    exact mapTwo_tmul_assoc L₁.carrier L₂.carrier L₃.carrier

/-- Action of `Isometry.tensorProductAssoc` on pure tensors. -/
@[simp, grind =]
theorem tensorProductAssoc_tmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (L₃ : TauCeti.IntegralLattice V₃)
    (x₁ : V₁) (x₂ : V₂) (x₃ : V₃) :
    tensorProductAssoc L₁ L₂ L₃ ((x₁ ⊗ₜ[ℚ] x₂) ⊗ₜ[ℚ] x₃) = x₁ ⊗ₜ[ℚ] (x₂ ⊗ₜ[ℚ] x₃) := by
  rfl

/-- Inverse action of `Isometry.tensorProductAssoc` on pure tensors. -/
@[simp, grind =]
theorem tensorProductAssoc_symm_tmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (L₃ : TauCeti.IntegralLattice V₃)
    (x₁ : V₁) (x₂ : V₂) (x₃ : V₃) :
    (tensorProductAssoc L₁ L₂ L₃).symm (x₁ ⊗ₜ[ℚ] (x₂ ⊗ₜ[ℚ] x₃)) =
      (x₁ ⊗ₜ[ℚ] x₂) ⊗ₜ[ℚ] x₃ := by
  apply EquivLike.injective (tensorProductAssoc L₁ L₂ L₃)
  rw [apply_symm_apply, tensorProductAssoc_tmul]

attribute [local ext] TensorProduct.ext in
/-- Left distributivity $L_1 \otimes (L_2 \perp L_3) \simeq (L_1 \otimes L_2) \perp (L_1 \otimes
L_3)$. -/
def tensorProductOrthogonalSum (L₁ : TauCeti.IntegralLattice V₁) (L₂ : TauCeti.IntegralLattice V₂)
    (L₃ : TauCeti.IntegralLattice V₃) :
    TauCeti.IntegralLattice.Isometry (IntegralLattice.tensorProduct L₁ (L₂.orthogonalSum L₃))
      ((IntegralLattice.tensorProduct L₁ L₂).orthogonalSum
        (IntegralLattice.tensorProduct L₁ L₃)) where
  toIsometryEquiv :=
    { toLinearEquiv := TensorProduct.prodRight ℚ ℚ V₁ V₂ V₃
      map_app' := fun x y ↦ by
        let φ := (TensorProduct.prodRight ℚ ℚ V₁ V₂ V₃).toLinearMap
        exact LinearMap.BilinForm.congr_fun
          (by ext <;> simp [φ] :
            ((IntegralLattice.tensorProduct L₁ L₂).orthogonalSum
                (IntegralLattice.tensorProduct L₁ L₃)).form.comp φ φ =
              (IntegralLattice.tensorProduct L₁ (L₂.orthogonalSum L₃)).form) x y }
  map_carrier := by
    rw [tensorProduct_carrier, orthogonalSum_carrier, orthogonalSum_carrier,
      tensorProduct_carrier, tensorProduct_carrier]
    exact mapTwo_tmul_prod L₁.carrier L₂.carrier L₃.carrier

/-- Action of `Isometry.tensorProductOrthogonalSum` on a pure tensor. -/
@[simp, grind =]
theorem tensorProductOrthogonalSum_tmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (L₃ : TauCeti.IntegralLattice V₃)
    (x₁ : V₁) (p : V₂ × V₃) :
    tensorProductOrthogonalSum L₁ L₂ L₃ (x₁ ⊗ₜ[ℚ] p) = (x₁ ⊗ₜ[ℚ] p.1, x₁ ⊗ₜ[ℚ] p.2) := by
  rfl

/-- Inverse action of `Isometry.tensorProductOrthogonalSum` on pairs of pure tensors. -/
@[simp, grind =]
theorem tensorProductOrthogonalSum_symm_tmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (L₃ : TauCeti.IntegralLattice V₃)
    (x₁ : V₁) (x₂ : V₂) (x₃ : V₃) :
    (tensorProductOrthogonalSum L₁ L₂ L₃).symm (x₁ ⊗ₜ[ℚ] x₂, x₁ ⊗ₜ[ℚ] x₃) =
      x₁ ⊗ₜ[ℚ] (x₂, x₃) := by
  apply EquivLike.injective (tensorProductOrthogonalSum L₁ L₂ L₃)
  rw [apply_symm_apply, tensorProductOrthogonalSum_tmul]

/-- Right distributivity $(L_1 \perp L_2) \otimes L_3 \simeq (L_1 \otimes L_3) \perp (L_2
\otimes L_3)$. -/
def orthogonalSumTensorProduct (L₁ : TauCeti.IntegralLattice V₁) (L₂ : TauCeti.IntegralLattice V₂)
    (L₃ : TauCeti.IntegralLattice V₃) :
    TauCeti.IntegralLattice.Isometry (IntegralLattice.tensorProduct (L₁.orthogonalSum L₂) L₃)
      ((IntegralLattice.tensorProduct L₁ L₃).orthogonalSum
        (IntegralLattice.tensorProduct L₂ L₃)) :=
  (tensorProductComm (L₁.orthogonalSum L₂) L₃).trans <|
    (tensorProductOrthogonalSum L₃ L₁ L₂).trans <|
      (tensorProductComm L₃ L₁).orthogonalSum (tensorProductComm L₃ L₂)

/-- Action of `Isometry.orthogonalSumTensorProduct` on a pure tensor. -/
@[simp, grind =]
theorem orthogonalSumTensorProduct_tmul (L₁ : TauCeti.IntegralLattice V₁)
    (L₂ : TauCeti.IntegralLattice V₂) (L₃ : TauCeti.IntegralLattice V₃)
    (p : V₁ × V₂) (x₃ : V₃) :
    orthogonalSumTensorProduct L₁ L₂ L₃ (p ⊗ₜ[ℚ] x₃) = (p.1 ⊗ₜ[ℚ] x₃, p.2 ⊗ₜ[ℚ] x₃) := by
  rw [orthogonalSumTensorProduct, trans_apply, trans_apply, tensorProductComm_tmul,
    tensorProductOrthogonalSum_tmul, orthogonalSum_apply, tensorProductComm_tmul,
    tensorProductComm_tmul]

/-- Rank-one scaling isometry $\langle a \rangle \otimes L \simeq a \cdot L$ for $a \in
\mathbb{Z}$. -/
noncomputable def rankOneTensorProduct (a : ℤ) (L : TauCeti.IntegralLattice V) :
    TauCeti.IntegralLattice.Isometry (IntegralLattice.tensorProduct (rankOne a) L) (a • L) where
  toIsometryEquiv :=
    { toLinearEquiv := TensorProduct.lid ℚ V
      map_app' := fun x y ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul r₁ v₁ =>
          induction y using TensorProduct.inductionOn with
          | tmul r₂ v₂ =>
            simp only [smul_form, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
              LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul, LinearMap.smul_apply,
              coe_form_apply, smul_eq_mul, tensorProduct_form,
              LinearMap.BilinForm.tensorDistrib_tmul, rankOne_form_apply]
            ring
          | add w₁ w₂ h₁ h₂ =>
            simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe,
              map_add] at h₁ h₂ ⊢
            rw [h₁, h₂]
        | add z₁ z₂ h₁ h₂ =>
          simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe,
            map_add, LinearMap.add_apply] at h₁ h₂ ⊢
          rw [h₁, h₂] }
  map_carrier := by
    rw [tensorProduct_carrier, smul_carrier]
    exact mapTwo_tmul_rankOne a L.carrier

/-- Action of `Isometry.rankOneTensorProduct` on a pure tensor. -/
@[simp, grind =]
theorem rankOneTensorProduct_tmul (a : ℤ) (L : TauCeti.IntegralLattice V)
    (r : ℚ) (x : V) :
    rankOneTensorProduct a L (r ⊗ₜ[ℚ] x) = r • x :=
  TensorProduct.lid_tmul x r

/-- Inverse action of `Isometry.rankOneTensorProduct`. -/
@[simp, grind =]
theorem rankOneTensorProduct_symm_apply (a : ℤ) (L : TauCeti.IntegralLattice V)
    (x : V) :
    (rankOneTensorProduct a L).symm x = (1 : ℚ) ⊗ₜ[ℚ] x := by
  apply EquivLike.injective (rankOneTensorProduct a L)
  rw [apply_symm_apply, rankOneTensorProduct_tmul, one_smul]

end Isometry

end MonoidalIsometries

-- Sanity check verifying rank, determinant, and signature on `rankOne 2 ⊗ rankOne (-3)`.
example :
    Module.finrank ℤ (tensorProduct (rankOne 2) (rankOne (-3))) = 1 ∧
      (tensorProduct (rankOne 2) (rankOne (-3))).determinant = -6 ∧
      (tensorProduct (rankOne 2) (rankOne (-3))).sigNeg = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_tensorProduct, finrank_rankOne, finrank_rankOne, mul_one]
  · rw [determinant_tensorProduct, finrank_rankOne, finrank_rankOne, rankOne_determinant,
      rankOne_determinant]
    norm_num
  · have h2 := rankOne_signature_of_pos (by norm_num : (0 : ℤ) < 2)
    have h3 := rankOne_signature_of_neg (by norm_num : (-3 : ℤ) < 0)
    simp only [Prod.mk.injEq] at h2 h3
    rw [sigNeg_tensorProduct, h2.1, h2.2.2, h3.1, h3.2.2]

end PaperLib.IntegralLattice
