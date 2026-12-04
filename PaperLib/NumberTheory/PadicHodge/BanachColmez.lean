/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Stability.AbelianSlope

import Mathlib.Algebra.Homology.ShortComplex.Pullback
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# Banach–Colmez Categories, Curvature Filtrations, and Categorified Height

Reusable categorical infrastructure for Banach–Colmez abelian categories equipped with an additive
dimension–height pair `(dim, ht)`, curvature sign structures and canonical two-step filtrations,
and categorified height functors `(h, ext1)` with five-lemma height deduction.

## Main declarations

* **Dimension–height**: `PadicHodge.IsBanachColmezDimHt`, `PadicHodge.dim_congr`,
  `PadicHodge.ht_congr`, `PadicHodge.dim_shortExact`, `PadicHodge.ht_shortExact`,
  `PadicHodge.dim_biprod`, `PadicHodge.ht_biprod`, `PadicHodge.dim_kernel_add_dim_image`,
  `PadicHodge.ht_kernel_add_ht_image`, `PadicHodge.dim_cokernel_add_dim_image`,
  `PadicHodge.ht_cokernel_add_ht_image`, `PadicHodge.ht_nonneg_of_dim_eq_zero`,
  `PadicHodge.isZero_of_dim_eq_zero_of_ht_eq_zero`, `PadicHodge.bcRank`, `PadicHodge.bcDeg`,
  `PadicHodge.isRudakovSemistable_bcRank_bcDeg_iff`.
* **Curvature & filtration**: `PadicHodge.HasCurvatureStructure`, `PadicHodge.HasPosCurvature`,
  `PadicHodge.IsZeroCurvature`, `PadicHodge.HasNegCurvature`, `PadicHodge.HasNonposCurvature`,
  `PadicHodge.HasNonnegCurvature`, `PadicHodge.isZeroCurvature_iff_nonpos_and_nonneg`,
  `PadicHodge.isZeroCurvature_of_nonpos_of_ht_zero`,
  `PadicHodge.isZeroCurvature_of_nonneg_of_ht_zero`, `PadicHodge.exists_canonicalFiltration`,
  `PadicHodge.canonicalFiltration_unique`, `PadicHodge.hasNonposCurvature_quot_pos`,
  `PadicHodge.hom_factors_through_nonposQuot`,
  `PadicHodge.hasNonposCurvature_iff_shortExact_dim_zero_zeroCurvature`,
  `PadicHodge.ht_nonneg_of_nonposCurvature`,
  `PadicHodge.hasNonposCurvature_iff_of_shortExact_zeroCurvature`,
  `PadicHodge.hasNonnegCurvature_iff_of_shortExact_zeroCurvature`,
  `PadicHodge.isZeroCurvature_iff_of_shortExact_zeroCurvature`.
* **Categorified height**: `PadicHodge.IsCategorifiedHeightFunctor`,
  `PadicHodge.isZero_h_of_zeroCurvature`, `PadicHodge.ext1_isZero_of_nonposCurvature`,
  `PadicHodge.shortExact_h_of_nonposCurvature`, `PadicHodge.finrank_h_of_nonposCurvature`,
  `PadicHodge.finrank_h_eq_ht_add_finrank_ext1`, `PadicHodge.exact_h_of_exact_nonpos`,
  `PadicHodge.ht_eq_of_fiveLemma_h`.
* **Witnesses**: `PadicHodge.ratDualCategorifiedHeight_witness`,
  `PadicHodge.exists_nonneg_ht_zero_not_zeroCurvature`.
-/

@[expose] public section

namespace PadicHodge

open CategoryTheory CategoryTheory.Limits Opposite

universe w' w v u

/-! ### 1. Dimension–height abelian categories -/

section DimHt

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞]

/-- A Banach–Colmez dimension–height pair `(dim, ht)` on an abelian category `𝒞`. -/
class IsBanachColmezDimHt (dim : 𝒞 → ℕ) (ht : 𝒞 → ℤ) : Prop extends
    CategoryTheory.IsAdditiveRankDegree dim ht

private lemma isZero_of_hom_id_eq_zero {W : 𝒞} (h : (𝟙 W : W ⟶ W) = 0) : IsZero W :=
  (IsZero.iff_id_eq_zero W).mpr h

private lemma shortExact_cokernel {A B : 𝒞} (i : A ⟶ B) [Mono i] :
    (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance

private lemma shortExact_kernel {A B : 𝒞} (p : A ⟶ B) [Epi p] :
    (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel p) inferInstance inferInstance

private lemma shortExact_kernel_factorThruImage {W₁ W₂ : 𝒞} (f : W₁ ⟶ W₂) :
    (ShortComplex.mk (kernel.ι f) (Limits.factorThruImage f) (by
      rw [← cancel_mono (Limits.image.ι f), Category.assoc, Limits.image.fac,
        kernel.condition, zero_comp])).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
    (fun k hk ↦ kernel.lift f k (by rw [← Limits.image.fac f, ← Category.assoc, hk, zero_comp]))
    (fun k hk ↦ kernel.lift_ι f k _) (fun k hk b hb ↦ by
      rw [← cancel_mono (kernel.ι f), hb, kernel.lift_ι]))) inferInstance inferInstance

private lemma shortExact_image_cokernel {W₁ W₂ : 𝒞} (f : W₁ ⟶ W₂) :
    (ShortComplex.mk (Limits.image.ι f) (cokernel.π f) (by
      rw [← cancel_epi (Limits.factorThruImage f), Limits.image.fac_assoc,
        cokernel.condition, comp_zero])).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofπ
    _ _ (fun k hk ↦ cokernel.desc f k (by rw [← Limits.image.fac f, Category.assoc, hk, comp_zero]))
    (fun k hk ↦ cokernel.π_desc f k _) (fun k hk b hb ↦ by
      rw [← cancel_epi (cokernel.π f), hb, cokernel.π_desc]))) inferInstance inferInstance

section WithDimHt

variable (dim : 𝒞 → ℕ) (ht : 𝒞 → ℤ) [IsBanachColmezDimHt dim ht]
include dim ht

/-- Dimension is invariant under isomorphism. -/
theorem dim_congr {W₁ W₂ : 𝒞} (e : W₁ ≅ W₂) : dim W₁ = dim W₂ :=
  CategoryTheory.IsAdditiveRankDegree.rk_congr (rk := dim) (deg := ht) e

/-- Height is invariant under isomorphism. -/
theorem ht_congr {W₁ W₂ : 𝒞} (e : W₁ ≅ W₂) : ht W₁ = ht W₂ :=
  CategoryTheory.IsAdditiveRankDegree.deg_congr (rk := dim) (deg := ht) e

/-- Dimension is additive on short exact sequences. -/
theorem dim_shortExact {S : ShortComplex 𝒞} (hS : S.ShortExact) : dim S.X₂ = dim S.X₁ + dim S.X₃ :=
  CategoryTheory.IsAdditiveRankDegree.rk_shortExact (rk := dim) (deg := ht) hS

/-- Height is additive on short exact sequences. -/
theorem ht_shortExact {S : ShortComplex 𝒞} (hS : S.ShortExact) : ht S.X₂ = ht S.X₁ + ht S.X₃ :=
  CategoryTheory.IsAdditiveRankDegree.deg_shortExact (rk := dim) (deg := ht) hS

/-- Dimension is additive on binary biproducts. -/
theorem dim_biprod (W₁ W₂ : 𝒞) : dim (W₁ ⊞ W₂) = dim W₁ + dim W₂ :=
  dim_shortExact dim ht (ShortComplex.Splitting.ofHasBinaryBiproduct W₁ W₂).shortExact

/-- Height is additive on binary biproducts. -/
theorem ht_biprod (W₁ W₂ : 𝒞) : ht (W₁ ⊞ W₂) = ht W₁ + ht W₂ :=
  ht_shortExact dim ht (ShortComplex.Splitting.ofHasBinaryBiproduct W₁ W₂).shortExact

/-- Any zero object has dimension `0`. -/
theorem dim_eq_zero_of_isZero {W : 𝒞} (hW : IsZero W) : dim W = 0 :=
  CategoryTheory.IsAdditiveRankDegree.rk_eq_zero_of_isZero dim ht hW

/-- Any zero object has height `0`. -/
theorem ht_eq_zero_of_isZero {W : 𝒞} (hW : IsZero W) : ht W = 0 :=
  CategoryTheory.IsAdditiveRankDegree.deg_eq_zero_of_isZero dim ht hW

/-- Any nonzero object of dimension `0` has strictly positive height. -/
theorem ht_pos_of_dim_eq_zero {W : 𝒞} (hdim : dim W = 0) (hW : ¬ IsZero W) : 0 < ht W :=
  CategoryTheory.IsAdditiveRankDegree.deg_pos_of_rk_eq_zero (rk := dim) (deg := ht) hdim hW

/-- Every object of dimension `0` has nonnegative height. -/
theorem ht_nonneg_of_dim_eq_zero {W : 𝒞} (hdim : dim W = 0) : 0 ≤ ht W := by
  by_cases hW : IsZero W
  · rw [ht_eq_zero_of_isZero dim ht hW]
  · exact (ht_pos_of_dim_eq_zero dim ht hdim hW).le

/-- An object of dimension `0` and height `0` is a zero object. -/
theorem isZero_of_dim_eq_zero_of_ht_eq_zero {W : 𝒞} (hdim : dim W = 0) (hht : ht W = 0) :
    IsZero W := by
  by_contra hW; exact (ht_pos_of_dim_eq_zero dim ht hdim hW).ne' hht

/-- Dimension additivity `dim (ker f) + dim (im f) = dim W₁` for any morphism `f : W₁ ⟶ W₂`. -/
theorem dim_kernel_add_dim_image {W₁ W₂ : 𝒞} (f : W₁ ⟶ W₂) :
    dim (kernel f) + dim (Limits.image f) = dim W₁ :=
  (dim_shortExact dim ht (shortExact_kernel_factorThruImage f)).symm

/-- Height additivity `ht (ker f) + ht (im f) = ht W₁` for any morphism `f : W₁ ⟶ W₂`. -/
theorem ht_kernel_add_ht_image {W₁ W₂ : 𝒞} (f : W₁ ⟶ W₂) :
    ht (kernel f) + ht (Limits.image f) = ht W₁ :=
  (ht_shortExact dim ht (shortExact_kernel_factorThruImage f)).symm

/-- Dimension additivity `dim (coker f) + dim (im f) = dim W₂` for any morphism `f : W₁ ⟶ W₂`. -/
theorem dim_cokernel_add_dim_image {W₁ W₂ : 𝒞} (f : W₁ ⟶ W₂) :
    dim (cokernel f) + dim (Limits.image f) = dim W₂ := by
  have h := dim_shortExact dim ht (shortExact_image_cokernel f); dsimp at h; omega

/-- Height additivity `ht (coker f) + ht (im f) = ht W₂` for any morphism `f : W₁ ⟶ W₂`. -/
theorem ht_cokernel_add_ht_image {W₁ W₂ : 𝒞} (f : W₁ ⟶ W₂) :
    ht (cokernel f) + ht (Limits.image f) = ht W₂ := by
  have h := ht_shortExact dim ht (shortExact_image_cokernel f); dsimp at h; omega

/-- Monomorphisms do not increase dimension. -/
theorem dim_le_of_mono {U W : 𝒞} (i : U ⟶ W) [Mono i] : dim U ≤ dim W := by
  have h := dim_shortExact dim ht (shortExact_cokernel i); dsimp at h; omega

/-- Epimorphisms do not increase dimension. -/
theorem dim_le_of_epi {W Q : 𝒞} (p : W ⟶ Q) [Epi p] : dim Q ≤ dim W := by
  have h := dim_shortExact dim ht (shortExact_kernel p); dsimp at h; omega

end WithDimHt

end DimHt

section HNDuality

/-- Harder–Narasimhan rank function `rk⁻ = dim` on `𝒞`. -/
def bcRank {𝒞 : Type u} (dim : 𝒞 → ℕ) (W : 𝒞) : ℕ := dim W

/-- Definitional expansion of `PadicHodge.bcRank`. -/
theorem bcRank_def {𝒞 : Type u} (dim : 𝒞 → ℕ) (W : 𝒞) : bcRank dim W = dim W := (rfl)

/-- Evaluation formula for `PadicHodge.bcRank`. -/
@[simp, grind =] theorem bcRank_apply {𝒞 : Type u} (dim : 𝒞 → ℕ) (W : 𝒞) :
    bcRank dim W = dim W := rfl

/-- Harder–Narasimhan degree function `deg⁻ = -ht` on `𝒞`. -/
def bcDeg {𝒞 : Type u} (ht : 𝒞 → ℤ) (W : 𝒞) : ℤ := -ht W

/-- Definitional expansion of `PadicHodge.bcDeg`. -/
theorem bcDeg_def {𝒞 : Type u} (ht : 𝒞 → ℤ) (W : 𝒞) : bcDeg ht W = -ht W := (rfl)

/-- Evaluation formula for `PadicHodge.bcDeg`. -/
@[simp, grind =] theorem bcDeg_apply {𝒞 : Type u} (ht : 𝒞 → ℤ) (W : 𝒞) :
    bcDeg ht W = -ht W := rfl

variable {𝒞 : Type u} [Category.{v} 𝒞]

/-- Harder–Narasimhan slope duality (`rk⁻ = dim`, `deg⁻ = -ht`). -/
theorem isRudakovSemistable_bcRank_bcDeg_iff (dim : 𝒞 → ℕ) (ht : 𝒞 → ℤ) (W : 𝒞) :
    CategoryTheory.IsRudakovSemistable (bcRank dim) (bcDeg ht) W ↔
      ¬ IsZero W ∧ ∀ ⦃U : 𝒞⦄ (i : U ⟶ W) [Mono i],
        ht W * (dim U : ℤ) ≤ ht U * (dim W : ℤ) := by
  rw [CategoryTheory.isRudakovSemistable_iff]
  refine and_congr_right fun _ ↦ forall₃_congr fun U i _ ↦ ?_
  simp only [bcRank_apply, bcDeg_apply, neg_mul]; exact neg_le_neg_iff

variable [Abelian 𝒞]

/-- `bcDeg` is invariant under isomorphism. -/
theorem bcDeg_congr (dim : 𝒞 → ℕ) (ht : 𝒞 → ℤ) [IsBanachColmezDimHt dim ht]
    {W₁ W₂ : 𝒞} (e : W₁ ≅ W₂) : bcDeg ht W₁ = bcDeg ht W₂ := by
  simp [ht_congr dim ht e]

/-- `bcDeg` is additive on short exact sequences. -/
theorem bcDeg_shortExact (dim : 𝒞 → ℕ) (ht : 𝒞 → ℤ) [IsBanachColmezDimHt dim ht]
    {S : ShortComplex 𝒞} (hS : S.ShortExact) :
    bcDeg ht S.X₂ = bcDeg ht S.X₁ + bcDeg ht S.X₃ := by
  simp only [bcDeg_apply, ht_shortExact dim ht hS, neg_add]

/-- Every nonzero object of dimension `0` has strictly negative `bcDeg`. -/
theorem bcDeg_neg_of_dim_eq_zero (dim : 𝒞 → ℕ) (ht : 𝒞 → ℤ) [IsBanachColmezDimHt dim ht]
    {W : 𝒞} (hdim : dim W = 0) (hW : ¬ IsZero W) : bcDeg ht W < 0 := by
  simpa [bcDeg_apply] using ht_pos_of_dim_eq_zero dim ht hdim hW

end HNDuality

/-! ### 2. Curvature sign structure and canonical filtration -/

section Curvature

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞]

/-- Curvature sign structure on an abelian category `(𝒞, dim, ht)`: five sign predicates
(`> 0`, `= 0`, `< 0`, `≤ 0`, `≥ 0`), Hom-orthogonality, closure under subobjects, quotients, and
extensions, height sign relations, existence of the canonical two-step filtration, and the
extension presentation of nonpositive-curvature objects. -/
class HasCurvatureStructure (dim : 𝒞 → ℕ) (ht : 𝒞 → ℤ) [IsBanachColmezDimHt dim ht] where
  /-- Curvature strictly positive (`> 0`). -/
  hasPosCurvature : 𝒞 → Prop
  /-- Curvature zero (`= 0`). -/
  isZeroCurvature : 𝒞 → Prop
  /-- Curvature strictly negative (`< 0`). -/
  hasNegCurvature : 𝒞 → Prop
  /-- Curvature nonpositive (`≤ 0`). -/
  hasNonposCurvature : 𝒞 → Prop
  /-- Curvature nonnegative (`≥ 0`). -/
  hasNonnegCurvature : 𝒞 → Prop
  /-- Curvature `> 0` implies `≥ 0`. -/
  hasNonnegCurvature_of_pos : ∀ ⦃W : 𝒞⦄, hasPosCurvature W → hasNonnegCurvature W
  /-- Curvature `= 0` implies `≤ 0`. -/
  hasNonposCurvature_of_zero : ∀ ⦃W : 𝒞⦄, isZeroCurvature W → hasNonposCurvature W
  /-- Curvature `= 0` implies `≥ 0`. -/
  hasNonnegCurvature_of_zero : ∀ ⦃W : 𝒞⦄, isZeroCurvature W → hasNonnegCurvature W
  /-- Curvature `< 0` implies `≤ 0`. -/
  hasNonposCurvature_of_neg : ∀ ⦃W : 𝒞⦄, hasNegCurvature W → hasNonposCurvature W
  /-- Curvature `= 0` is invariant under isomorphism. -/
  isZeroCurvature_congr : ∀ ⦃W₁ W₂ : 𝒞⦄, (W₁ ≅ W₂) → (isZeroCurvature W₁ ↔ isZeroCurvature W₂)
  /-- Morphisms from curvature `> 0` to curvature `≤ 0` vanish. -/
  hom_eq_zero_of_pos_of_nonpos :
    ∀ ⦃W W' : 𝒞⦄, hasPosCurvature W → hasNonposCurvature W' → ∀ f : W ⟶ W', f = 0
  /-- Morphisms from curvature `≥ 0` to curvature `< 0` vanish. -/
  hom_eq_zero_of_nonneg_of_neg :
    ∀ ⦃W W' : 𝒞⦄, hasNonnegCurvature W → hasNegCurvature W' → ∀ f : W ⟶ W', f = 0
  /-- Subobjects of curvature `≤ 0` objects have curvature `≤ 0`. -/
  hasNonposCurvature_of_mono :
    ∀ ⦃U W : 𝒞⦄ (i : U ⟶ W) [Mono i], hasNonposCurvature W → hasNonposCurvature U
  /-- Subobjects of curvature `< 0` objects have curvature `< 0`. -/
  hasNegCurvature_of_mono :
    ∀ ⦃U W : 𝒞⦄ (i : U ⟶ W) [Mono i], hasNegCurvature W → hasNegCurvature U
  /-- Quotients of curvature `≥ 0` objects have curvature `≥ 0`. -/
  hasNonnegCurvature_of_epi :
    ∀ ⦃W Q : 𝒞⦄ (p : W ⟶ Q) [Epi p], hasNonnegCurvature W → hasNonnegCurvature Q
  /-- Quotients of curvature `> 0` objects have curvature `> 0`. -/
  hasPosCurvature_of_epi :
    ∀ ⦃W Q : 𝒞⦄ (p : W ⟶ Q) [Epi p], hasPosCurvature W → hasPosCurvature Q
  /-- Curvature `≤ 0` is closed under extensions. -/
  hasNonposCurvature_of_shortExact : ∀ ⦃S : ShortComplex 𝒞⦄, S.ShortExact →
    hasNonposCurvature S.X₁ → hasNonposCurvature S.X₃ → hasNonposCurvature S.X₂
  /-- Curvature `≥ 0` is closed under extensions. -/
  hasNonnegCurvature_of_shortExact : ∀ ⦃S : ShortComplex 𝒞⦄, S.ShortExact →
    hasNonnegCurvature S.X₁ → hasNonnegCurvature S.X₃ → hasNonnegCurvature S.X₂
  /-- Cokernels of monomorphisms between curvature `0` objects have curvature `0`. -/
  isZeroCurvature_cokernel_of_mono : ∀ ⦃M P : 𝒞⦄ (i : M ⟶ P) [Mono i],
    isZeroCurvature M → isZeroCurvature P → isZeroCurvature (cokernel i)
  /-- Curvature `0` implies height `0`. -/
  ht_eq_zero_of_zeroCurvature : ∀ ⦃W : 𝒞⦄, isZeroCurvature W → ht W = 0
  /-- Curvature `< 0` implies strictly positive height on nonzero objects. -/
  ht_pos_of_negCurvature : ∀ ⦃W : 𝒞⦄, hasNegCurvature W → ¬ IsZero W → 0 < ht W
  /-- Curvature `> 0` implies nonpositive height. -/
  ht_nonpos_of_posCurvature : ∀ ⦃W : 𝒞⦄, hasPosCurvature W → ht W ≤ 0
  /-- Existence of the canonical two-step curvature filtration `W_{>0} ↣ W_{≥0} ↣ W`. -/
  exists_canonicalFiltration : ∀ (W : 𝒞),
    ∃ (W_pos W_nonneg : 𝒞) (i_pos : W_pos ⟶ W_nonneg) (i_nonneg : W_nonneg ⟶ W),
      Mono i_pos ∧ Mono i_nonneg ∧
      hasPosCurvature W_pos ∧ isZeroCurvature (cokernel i_pos) ∧ hasNegCurvature (cokernel i_nonneg)
  /-- Every curvature `≤ 0` object is an extension of a curvature `0` object by a dimension `0`
  subobject. -/
  exists_shortExact_of_hasNonposCurvature : ∀ (W : 𝒞), hasNonposCurvature W →
    ∃ (S : ShortComplex 𝒞), S.ShortExact ∧ S.X₂ = W ∧ dim S.X₁ = 0 ∧ isZeroCurvature S.X₃

variable (dim : 𝒞 → ℕ) (ht : 𝒞 → ℤ) [IsBanachColmezDimHt dim ht] [HasCurvatureStructure dim ht]

/-- Object `W` has curvature `> 0`. -/
def HasPosCurvature (W : 𝒞) : Prop :=
  HasCurvatureStructure.hasPosCurvature (dim := dim) (ht := ht) W

/-- Definitional expansion of `PadicHodge.HasPosCurvature`. -/
theorem hasPosCurvature_def (W : 𝒞) : HasPosCurvature dim ht W =
    HasCurvatureStructure.hasPosCurvature (dim := dim) (ht := ht) W := (rfl)

/-- Object `W` has curvature `= 0`. -/
def IsZeroCurvature (W : 𝒞) : Prop :=
  HasCurvatureStructure.isZeroCurvature (dim := dim) (ht := ht) W

/-- Definitional expansion of `PadicHodge.IsZeroCurvature`. -/
theorem isZeroCurvature_def (W : 𝒞) : IsZeroCurvature dim ht W =
    HasCurvatureStructure.isZeroCurvature (dim := dim) (ht := ht) W := (rfl)

/-- Object `W` has curvature `< 0`. -/
def HasNegCurvature (W : 𝒞) : Prop :=
  HasCurvatureStructure.hasNegCurvature (dim := dim) (ht := ht) W

/-- Definitional expansion of `PadicHodge.HasNegCurvature`. -/
theorem hasNegCurvature_def (W : 𝒞) : HasNegCurvature dim ht W =
    HasCurvatureStructure.hasNegCurvature (dim := dim) (ht := ht) W := (rfl)

/-- Object `W` has curvature `≤ 0`. -/
def HasNonposCurvature (W : 𝒞) : Prop :=
  HasCurvatureStructure.hasNonposCurvature (dim := dim) (ht := ht) W

/-- Definitional expansion of `PadicHodge.HasNonposCurvature`. -/
theorem hasNonposCurvature_def (W : 𝒞) : HasNonposCurvature dim ht W =
    HasCurvatureStructure.hasNonposCurvature (dim := dim) (ht := ht) W := (rfl)

/-- Object `W` has curvature `≥ 0`. -/
def HasNonnegCurvature (W : 𝒞) : Prop :=
  HasCurvatureStructure.hasNonnegCurvature (dim := dim) (ht := ht) W

/-- Definitional expansion of `PadicHodge.HasNonnegCurvature`. -/
theorem hasNonnegCurvature_def (W : 𝒞) : HasNonnegCurvature dim ht W =
    HasCurvatureStructure.hasNonnegCurvature (dim := dim) (ht := ht) W := (rfl)

/-- Curvature `> 0` implies curvature `≥ 0`. -/
theorem hasNonnegCurvature_of_pos {W : 𝒞} (hW : HasPosCurvature dim ht W) :
    HasNonnegCurvature dim ht W :=
  HasCurvatureStructure.hasNonnegCurvature_of_pos hW

/-- Curvature `= 0` implies curvature `≤ 0`. -/
theorem hasNonposCurvature_of_zero {W : 𝒞} (hW : IsZeroCurvature dim ht W) :
    HasNonposCurvature dim ht W :=
  HasCurvatureStructure.hasNonposCurvature_of_zero hW

/-- Curvature `= 0` implies curvature `≥ 0`. -/
theorem hasNonnegCurvature_of_zero {W : 𝒞} (hW : IsZeroCurvature dim ht W) :
    HasNonnegCurvature dim ht W :=
  HasCurvatureStructure.hasNonnegCurvature_of_zero hW

/-- Curvature `< 0` implies curvature `≤ 0`. -/
theorem hasNonposCurvature_of_neg {W : 𝒞} (hW : HasNegCurvature dim ht W) :
    HasNonposCurvature dim ht W :=
  HasCurvatureStructure.hasNonposCurvature_of_neg hW

/-- Curvature `> 0` is invariant under isomorphism. -/
theorem hasPosCurvature_congr {W₁ W₂ : 𝒞} (e : W₁ ≅ W₂) :
    HasPosCurvature dim ht W₁ ↔ HasPosCurvature dim ht W₂ :=
  ⟨fun h ↦ HasCurvatureStructure.hasPosCurvature_of_epi e.hom h,
    fun h ↦ HasCurvatureStructure.hasPosCurvature_of_epi e.inv h⟩

/-- Curvature `= 0` is invariant under isomorphism. -/
theorem isZeroCurvature_congr {W₁ W₂ : 𝒞} (e : W₁ ≅ W₂) :
    IsZeroCurvature dim ht W₁ ↔ IsZeroCurvature dim ht W₂ :=
  HasCurvatureStructure.isZeroCurvature_congr e

/-- Curvature `≤ 0` is invariant under isomorphism. -/
theorem hasNonposCurvature_congr {W₁ W₂ : 𝒞} (e : W₁ ≅ W₂) :
    HasNonposCurvature dim ht W₁ ↔ HasNonposCurvature dim ht W₂ :=
  ⟨fun h ↦ HasCurvatureStructure.hasNonposCurvature_of_mono e.inv h,
    fun h ↦ HasCurvatureStructure.hasNonposCurvature_of_mono e.hom h⟩

/-- Curvature `≥ 0` is invariant under isomorphism. -/
theorem hasNonnegCurvature_congr {W₁ W₂ : 𝒞} (e : W₁ ≅ W₂) :
    HasNonnegCurvature dim ht W₁ ↔ HasNonnegCurvature dim ht W₂ :=
  ⟨fun h ↦ HasCurvatureStructure.hasNonnegCurvature_of_epi e.hom h,
    fun h ↦ HasCurvatureStructure.hasNonnegCurvature_of_epi e.inv h⟩

/-- Curvature `< 0` is invariant under isomorphism. -/
theorem hasNegCurvature_congr {W₁ W₂ : 𝒞} (e : W₁ ≅ W₂) :
    HasNegCurvature dim ht W₁ ↔ HasNegCurvature dim ht W₂ :=
  ⟨fun h ↦ HasCurvatureStructure.hasNegCurvature_of_mono e.inv h,
    fun h ↦ HasCurvatureStructure.hasNegCurvature_of_mono e.hom h⟩

/-- Subobjects of curvature `≤ 0` objects have curvature `≤ 0`. -/
theorem hasNonposCurvature_of_mono {U W : 𝒞} (i : U ⟶ W) [Mono i]
    (hW : HasNonposCurvature dim ht W) : HasNonposCurvature dim ht U :=
  HasCurvatureStructure.hasNonposCurvature_of_mono i hW

/-- Subobjects of curvature `< 0` objects have curvature `< 0`. -/
theorem hasNegCurvature_of_mono {U W : 𝒞} (i : U ⟶ W) [Mono i]
    (hW : HasNegCurvature dim ht W) : HasNegCurvature dim ht U :=
  HasCurvatureStructure.hasNegCurvature_of_mono i hW

/-- Quotients of curvature `≥ 0` objects have curvature `≥ 0`. -/
theorem hasNonnegCurvature_of_epi {W Q : 𝒞} (p : W ⟶ Q) [Epi p]
    (hW : HasNonnegCurvature dim ht W) : HasNonnegCurvature dim ht Q :=
  HasCurvatureStructure.hasNonnegCurvature_of_epi p hW

/-- Quotients of curvature `> 0` objects have curvature `> 0`. -/
theorem hasPosCurvature_of_epi {W Q : 𝒞} (p : W ⟶ Q) [Epi p]
    (hW : HasPosCurvature dim ht W) : HasPosCurvature dim ht Q :=
  HasCurvatureStructure.hasPosCurvature_of_epi p hW

/-- Curvature `≤ 0` is closed under extensions. -/
theorem hasNonposCurvature_of_shortExact {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : HasNonposCurvature dim ht S.X₁) (h₃ : HasNonposCurvature dim ht S.X₃) :
    HasNonposCurvature dim ht S.X₂ :=
  HasCurvatureStructure.hasNonposCurvature_of_shortExact hS h₁ h₃

/-- Curvature `≥ 0` is closed under extensions. -/
theorem hasNonnegCurvature_of_shortExact {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : HasNonnegCurvature dim ht S.X₁) (h₃ : HasNonnegCurvature dim ht S.X₃) :
    HasNonnegCurvature dim ht S.X₂ :=
  HasCurvatureStructure.hasNonnegCurvature_of_shortExact hS h₁ h₃

/-- Cokernels of monomorphisms between curvature `0` objects have curvature `0`. -/
theorem isZeroCurvature_cokernel_of_mono {M P : 𝒞} (i : M ⟶ P) [Mono i]
    (hM : IsZeroCurvature dim ht M) (hP : IsZeroCurvature dim ht P) :
    IsZeroCurvature dim ht (cokernel i) :=
  HasCurvatureStructure.isZeroCurvature_cokernel_of_mono i hM hP

/-- Every morphism from curvature `> 0` to curvature `≤ 0` vanishes. -/
theorem hom_eq_zero_of_pos_of_nonpos {W W' : 𝒞} (hW : HasPosCurvature dim ht W)
    (hW' : HasNonposCurvature dim ht W') (f : W ⟶ W') : f = 0 :=
  HasCurvatureStructure.hom_eq_zero_of_pos_of_nonpos hW hW' f

/-- Every morphism from curvature `≥ 0` to curvature `< 0` vanishes. -/
theorem hom_eq_zero_of_nonneg_of_neg {W W' : 𝒞} (hW : HasNonnegCurvature dim ht W)
    (hW' : HasNegCurvature dim ht W') (f : W ⟶ W') : f = 0 :=
  HasCurvatureStructure.hom_eq_zero_of_nonneg_of_neg hW hW' f

/-- Curvature `0` implies height `0`. -/
theorem ht_eq_zero_of_zeroCurvature {W : 𝒞} (hW : IsZeroCurvature dim ht W) : ht W = 0 :=
  HasCurvatureStructure.ht_eq_zero_of_zeroCurvature hW

/-- Curvature `< 0` implies strictly positive height on nonzero objects. -/
theorem ht_pos_of_negCurvature {W : 𝒞} (hW : HasNegCurvature dim ht W) (hnz : ¬ IsZero W) :
    0 < ht W :=
  HasCurvatureStructure.ht_pos_of_negCurvature hW hnz

/-- Curvature `> 0` implies nonpositive height. -/
theorem ht_nonpos_of_posCurvature {W : 𝒞} (hW : HasPosCurvature dim ht W) : ht W ≤ 0 :=
  HasCurvatureStructure.ht_nonpos_of_posCurvature hW

/-- Existence of the canonical two-step filtration `W_{>0} ↣ W_{≥0} ↣ W`. -/
theorem exists_canonicalFiltration (W : 𝒞) :
    ∃ (W_pos W_nonneg : 𝒞) (i_pos : W_pos ⟶ W_nonneg) (i_nonneg : W_nonneg ⟶ W),
      Mono i_pos ∧ Mono i_nonneg ∧ HasPosCurvature dim ht W_pos ∧
      IsZeroCurvature dim ht (cokernel i_pos) ∧ HasNegCurvature dim ht (cokernel i_nonneg) :=
  HasCurvatureStructure.exists_canonicalFiltration W

private lemma isIso_cokernel_π_of_pos_of_nonpos {W_pos W_nonneg W : 𝒞} (i_pos : W_pos ⟶ W_nonneg)
    (i_nonneg : W_nonneg ⟶ W) [Mono i_pos] [Mono i_nonneg]
    (hpos : HasPosCurvature dim ht W_pos) (hle : HasNonposCurvature dim ht W) :
    IsIso (cokernel.π i_pos) :=
  (shortExact_cokernel i_pos).isIso_g_iff.mpr (isZero_of_hom_id_eq_zero
    ((cancel_mono (i_pos ≫ i_nonneg)).mp
      (by simp [hom_eq_zero_of_pos_of_nonpos dim ht hpos hle (i_pos ≫ i_nonneg)])))

private lemma isIso_of_nonneg_of_neg {W_nonneg W : 𝒞} (i_nonneg : W_nonneg ⟶ W) [Mono i_nonneg]
    (hge : HasNonnegCurvature dim ht W) (hneg : HasNegCurvature dim ht (cokernel i_nonneg)) :
    IsIso i_nonneg :=
  (shortExact_cokernel i_nonneg).isIso_f_iff.mpr (isZero_of_hom_id_eq_zero
    ((cancel_epi (cokernel.π i_nonneg)).mp
      (by simp [hom_eq_zero_of_nonneg_of_neg dim ht hge hneg _])))

/-- Zero objects have curvature `0`. -/
theorem isZeroCurvature_of_isZero {W : 𝒞} (hW : IsZero W) : IsZeroCurvature dim ht W := by
  obtain ⟨_, _, i_pos, i_nonneg, _, _, _, hzero, _⟩ := exists_canonicalFiltration dim ht W
  exact (isZeroCurvature_congr dim ht
    ((IsZero.of_epi (cokernel.π i_pos) (IsZero.of_mono i_nonneg hW)).iso hW)).mp hzero

/-- Zero objects have curvature `≤ 0`. -/
theorem hasNonposCurvature_of_isZero {W : 𝒞} (hW : IsZero W) : HasNonposCurvature dim ht W :=
  hasNonposCurvature_of_zero dim ht (isZeroCurvature_of_isZero dim ht hW)

/-- Zero objects have curvature `≥ 0`. -/
theorem hasNonnegCurvature_of_isZero {W : 𝒞} (hW : IsZero W) : HasNonnegCurvature dim ht W :=
  hasNonnegCurvature_of_zero dim ht (isZeroCurvature_of_isZero dim ht hW)

/-- Every object satisfies `IsZeroCurvature ↔ HasNonposCurvature ∧ HasNonnegCurvature`. -/
@[simp, grind =] theorem isZeroCurvature_iff_nonpos_and_nonneg (W : 𝒞) :
    IsZeroCurvature dim ht W ↔ HasNonposCurvature dim ht W ∧ HasNonnegCurvature dim ht W := by
  refine ⟨fun h ↦ ⟨hasNonposCurvature_of_zero dim ht h,
    hasNonnegCurvature_of_zero dim ht h⟩, fun ⟨hle, hge⟩ ↦ ?_⟩
  obtain ⟨_, _, i_pos, i_nonneg, _, _, hpos, hzero, hneg⟩ := exists_canonicalFiltration dim ht W
  have := isIso_cokernel_π_of_pos_of_nonpos dim ht i_pos i_nonneg hpos hle
  have := isIso_of_nonneg_of_neg dim ht i_nonneg hge hneg
  exact (isZeroCurvature_congr dim ht ((asIso (cokernel.π i_pos)).symm ≪≫ asIso i_nonneg)).mp hzero

/-- Curvature `= 0` is closed under extensions. -/
theorem isZeroCurvature_of_shortExact {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₁ : IsZeroCurvature dim ht S.X₁) (h₃ : IsZeroCurvature dim ht S.X₃) :
    IsZeroCurvature dim ht S.X₂ :=
  (isZeroCurvature_iff_nonpos_and_nonneg dim ht S.X₂).mpr
    ⟨hasNonposCurvature_of_shortExact dim ht hS
        (hasNonposCurvature_of_zero dim ht h₁) (hasNonposCurvature_of_zero dim ht h₃),
      hasNonnegCurvature_of_shortExact dim ht hS
        (hasNonnegCurvature_of_zero dim ht h₁) (hasNonnegCurvature_of_zero dim ht h₃)⟩

/-- Binary biproducts of curvature `0` objects have curvature `0`. -/
theorem isZeroCurvature_biprod {W₁ W₂ : 𝒞} (h₁ : IsZeroCurvature dim ht W₁)
    (h₂ : IsZeroCurvature dim ht W₂) : IsZeroCurvature dim ht (W₁ ⊞ W₂) :=
  isZeroCurvature_of_shortExact dim ht
    (ShortComplex.Splitting.ofHasBinaryBiproduct W₁ W₂).shortExact h₁ h₂

/-- Binary biproducts of curvature `≤ 0` objects have curvature `≤ 0`. -/
theorem hasNonposCurvature_biprod {W₁ W₂ : 𝒞} (h₁ : HasNonposCurvature dim ht W₁)
    (h₂ : HasNonposCurvature dim ht W₂) : HasNonposCurvature dim ht (W₁ ⊞ W₂) :=
  hasNonposCurvature_of_shortExact dim ht
    (ShortComplex.Splitting.ofHasBinaryBiproduct W₁ W₂).shortExact h₁ h₂

/-- Binary biproducts of curvature `≥ 0` objects have curvature `≥ 0`. -/
theorem hasNonnegCurvature_biprod {W₁ W₂ : 𝒞} (h₁ : HasNonnegCurvature dim ht W₁)
    (h₂ : HasNonnegCurvature dim ht W₂) : HasNonnegCurvature dim ht (W₁ ⊞ W₂) :=
  hasNonnegCurvature_of_shortExact dim ht
    (ShortComplex.Splitting.ofHasBinaryBiproduct W₁ W₂).shortExact h₁ h₂

/-- Subobjects of curvature `0` objects have curvature `≤ 0`. -/
theorem hasNonposCurvature_of_mono_zeroCurvature {U W : 𝒞} (i : U ⟶ W) [Mono i]
    (hW : IsZeroCurvature dim ht W) : HasNonposCurvature dim ht U :=
  hasNonposCurvature_of_mono dim ht i (hasNonposCurvature_of_zero dim ht hW)

/-- A curvature `≥ 0` subobject of a curvature `≤ 0` object has curvature `0`. -/
theorem isZeroCurvature_of_mono_of_nonneg {U W : 𝒞} (i : U ⟶ W) [Mono i]
    (hW : HasNonposCurvature dim ht W) (hU : HasNonnegCurvature dim ht U) :
    IsZeroCurvature dim ht U :=
  (isZeroCurvature_iff_nonpos_and_nonneg dim ht U).mpr
    ⟨hasNonposCurvature_of_mono dim ht i hW, hU⟩

/-- Any object of curvature `≤ 0` and height `0` has curvature `0`. -/
theorem isZeroCurvature_of_nonpos_of_ht_zero {W : 𝒞} (hle : HasNonposCurvature dim ht W)
    (hht : ht W = 0) : IsZeroCurvature dim ht W := by
  obtain ⟨_, W_nonneg, i_pos, i_nonneg, _, _, hpos, hzero, hneg⟩ :=
    exists_canonicalFiltration dim ht W
  have := isIso_cokernel_π_of_pos_of_nonpos dim ht i_pos i_nonneg hpos hle
  have hz_nn : IsZeroCurvature dim ht W_nonneg :=
    (isZeroCurvature_congr dim ht (asIso (cokernel.π i_pos))).mpr hzero
  have hht_add := ht_shortExact dim ht (shortExact_cokernel i_nonneg)
  dsimp at hht_add; rw [hht, ht_eq_zero_of_zeroCurvature dim ht hz_nn, zero_add] at hht_add
  have hQ0 : IsZero (cokernel i_nonneg) := by
    by_contra hnz; exact (ht_pos_of_negCurvature dim ht hneg hnz).ne hht_add
  have := (shortExact_cokernel i_nonneg).isIso_f_iff.mpr hQ0
  exact (isZeroCurvature_congr dim ht (asIso i_nonneg)).mp hz_nn

/-- A curvature `≥ 0` object of height `0` has curvature `0`, provided no nonzero curvature `> 0`
object has height `0`. -/
theorem isZeroCurvature_of_nonneg_of_ht_zero {W : 𝒞} (hge : HasNonnegCurvature dim ht W)
    (hht : ht W = 0) (hsharp : ∀ ⦃U : 𝒞⦄, HasPosCurvature dim ht U → ht U = 0 → IsZero U) :
    IsZeroCurvature dim ht W := by
  obtain ⟨_, _, i_pos, i_nonneg, _, _, hpos, hzero, hneg⟩ := exists_canonicalFiltration dim ht W
  have := isIso_of_nonneg_of_neg dim ht i_nonneg hge hneg
  have hht_nn : ht _ = 0 := (ht_congr dim ht (asIso i_nonneg)).trans hht
  have hht_add := ht_shortExact dim ht (shortExact_cokernel i_pos)
  dsimp at hht_add; rw [hht_nn, ht_eq_zero_of_zeroCurvature dim ht hzero, add_zero] at hht_add
  have := (shortExact_cokernel i_pos).isIso_g_iff.mpr (hsharp hpos hht_add.symm)
  exact (isZeroCurvature_congr dim ht ((asIso (cokernel.π i_pos)).symm ≪≫ asIso i_nonneg)).mp hzero

private lemma shortExact_cokernels_of_comp {A B C : 𝒞} (f : A ⟶ B) (g : B ⟶ C) [Mono g] :
    ∃ (ι : cokernel f ⟶ cokernel (f ≫ g)) (π : cokernel (f ≫ g) ⟶ cokernel g)
      (h : ι ≫ π = 0), (ShortComplex.mk ι π h).ShortExact ∧
      cokernel.π f ≫ ι = g ≫ cokernel.π (f ≫ g) ∧ cokernel.π (f ≫ g) ≫ π = cokernel.π g := by
  let S := CategoryTheory.kernelCokernelCompSequence f g
  have hex : S.Exact := CategoryTheory.kernelCokernelCompSequence_exact f g
  have hker_g : IsZero (kernel g) := isZero_of_hom_id_eq_zero
    ((cancel_mono (kernel.ι g)).mp (by rw [Category.id_comp, zero_comp, ← cancel_mono g]; simp))
  have hMono : Mono (hex.sc 3).f :=
    ((hex.sc 2).exact_iff_mono (hker_g.eq_of_src _ _)).mp (hex.exact 2)
  have hEpi : Epi (hex.sc 3).g := inferInstanceAs (Epi (cokernel.map (f ≫ g) g f (𝟙 _) (by simp)))
  exact ⟨(hex.sc 3).f, (hex.sc 3).g, (hex.sc 3).zero,
    ShortComplex.ShortExact.mk' (hex.exact 3) hMono hEpi, by simp [S], by simp [S]⟩

/-- The quotient `W / W_{>0}` of the canonical filtration has curvature `≤ 0`. -/
theorem hasNonposCurvature_quot_pos {W W_pos W_nonneg : 𝒞}
    {i_pos : W_pos ⟶ W_nonneg} {i_nonneg : W_nonneg ⟶ W} [Mono i_nonneg]
    (hzero : IsZeroCurvature dim ht (cokernel i_pos))
    (hneg : HasNegCurvature dim ht (cokernel i_nonneg)) :
    HasNonposCurvature dim ht (cokernel (i_pos ≫ i_nonneg)) := by
  obtain ⟨_, _, _, hS, _, _⟩ := shortExact_cokernels_of_comp i_pos i_nonneg
  exact hasNonposCurvature_of_shortExact dim ht hS
    (hasNonposCurvature_of_zero dim ht hzero) (hasNonposCurvature_of_neg dim ht hneg)

/-- Universal property of `W / W_{>0}`: every morphism from `W` to a curvature `≤ 0` object
factors uniquely through `W ⟶ cokernel i`. -/
theorem hom_factors_through_nonposQuot {W W_pos Q : 𝒞} (i : W_pos ⟶ W)
    (hpos : HasPosCurvature dim ht W_pos) (hQ : HasNonposCurvature dim ht Q) (f : W ⟶ Q) :
    ∃! g : cokernel i ⟶ Q, cokernel.π i ≫ g = f := by
  have h0 : i ≫ f = 0 := hom_eq_zero_of_pos_of_nonpos dim ht hpos hQ (i ≫ f)
  exact ⟨cokernel.desc i f h0, cokernel.π_desc i f h0, fun g hg ↦ by
    rw [← cancel_epi (cokernel.π i), hg, cokernel.π_desc]⟩

private noncomputable def isoOfMonoLifts {X X' Y Y' : 𝒞} (i : X ⟶ Y) (i' : X' ⟶ Y')
    [Mono i] [Mono i'] (eY : Y ≅ Y')
    (h₁ : (i ≫ eY.hom) ≫ cokernel.π i' = 0) (h₂ : (i' ≫ eY.inv) ≫ cokernel.π i = 0) :
    { e : X ≅ X' // e.hom ≫ i' = i ≫ eY.hom } := by
  let f := (shortExact_cokernel i').exact.lift (i ≫ eY.hom) h₁
  let g := (shortExact_cokernel i).exact.lift (i' ≫ eY.inv) h₂
  have hf : f ≫ i' = i ≫ eY.hom := (shortExact_cokernel i').exact.lift_f _ h₁
  have hg : g ≫ i = i' ≫ eY.inv := (shortExact_cokernel i).exact.lift_f _ h₂
  exact ⟨⟨f, g, (cancel_mono i).mp (by rw [Category.assoc, hg, ← Category.assoc, hf,
      Category.assoc, eY.hom_inv_id, Category.comp_id, Category.id_comp]),
    (cancel_mono i').mp (by rw [Category.assoc, hf, ← Category.assoc, hg,
      Category.assoc, eY.inv_hom_id, Category.comp_id, Category.id_comp])⟩, hf⟩

/-- Uniqueness of the canonical two-step curvature filtration up to unique isomorphism. -/
theorem canonicalFiltration_unique {W A B A' B' : 𝒞}
    (iAB : A ⟶ B) (iBW : B ⟶ W) (iA'B' : A' ⟶ B') (iB'W : B' ⟶ W)
    [Mono iAB] [Mono iBW] [Mono iA'B'] [Mono iB'W]
    (hA : HasPosCurvature dim ht A) (hBA : IsZeroCurvature dim ht (cokernel iAB))
    (hWB : HasNegCurvature dim ht (cokernel iBW))
    (hA' : HasPosCurvature dim ht A') (hB'A' : IsZeroCurvature dim ht (cokernel iA'B'))
    (hWB' : HasNegCurvature dim ht (cokernel iB'W)) :
    ∃ (eB : B ≅ B') (eA : A ≅ A'), eB.hom ≫ iB'W = iBW ∧ eA.hom ≫ iA'B' = iAB ≫ eB.hom := by
  have hB_ge := hasNonnegCurvature_of_shortExact dim ht (shortExact_cokernel iAB)
    (hasNonnegCurvature_of_pos dim ht hA) (hasNonnegCurvature_of_zero dim ht hBA)
  have hB'_ge := hasNonnegCurvature_of_shortExact dim ht (shortExact_cokernel iA'B')
    (hasNonnegCurvature_of_pos dim ht hA') (hasNonnegCurvature_of_zero dim ht hB'A')
  obtain ⟨eB, heB⟩ := isoOfMonoLifts iBW iB'W (Iso.refl W)
    (by simpa using hom_eq_zero_of_nonneg_of_neg dim ht hB_ge hWB' _)
    (by simpa using hom_eq_zero_of_nonneg_of_neg dim ht hB'_ge hWB _)
  obtain ⟨eA, heA⟩ := isoOfMonoLifts iAB iA'B' eB
    (hom_eq_zero_of_pos_of_nonpos dim ht hA (hasNonposCurvature_of_zero dim ht hB'A') _)
    (hom_eq_zero_of_pos_of_nonpos dim ht hA' (hasNonposCurvature_of_zero dim ht hBA) _)
  exact ⟨eB, eA, by simpa using heB, heA⟩

/-- Every object of dimension `0` has curvature `< 0`. -/
theorem hasNegCurvature_of_dim_eq_zero {V : 𝒞} (hdim : dim V = 0) : HasNegCurvature dim ht V := by
  obtain ⟨V_pos, _, i_pos, i_nonneg, _, _, hpos, hzero, hneg⟩ := exists_canonicalFiltration dim ht V
  have hdim_pos : dim V_pos = 0 := by have := dim_le_of_mono dim ht (i_pos ≫ i_nonneg); omega
  have hVpos0 : IsZero V_pos := isZero_of_dim_eq_zero_of_ht_eq_zero dim ht hdim_pos
    (le_antisymm (ht_nonpos_of_posCurvature dim ht hpos)
      (ht_nonneg_of_dim_eq_zero dim ht hdim_pos))
  have hdim_cok : dim (cokernel i_pos) = 0 := by
    have := dim_le_of_epi dim ht (cokernel.π i_pos)
    have := dim_le_of_mono dim ht i_nonneg; omega
  have := (shortExact_cokernel i_pos).isIso_f_iff.mpr
    (isZero_of_dim_eq_zero_of_ht_eq_zero dim ht hdim_cok (ht_eq_zero_of_zeroCurvature dim ht hzero))
  have := (shortExact_cokernel i_nonneg).isIso_g_iff.mpr (hVpos0.of_iso (asIso i_pos).symm)
  exact (hasNegCurvature_congr dim ht (asIso (cokernel.π i_nonneg))).mpr hneg

/-- Characterization of curvature `≤ 0`: `W` has curvature `≤ 0` if and only if `W` fits in a
short exact sequence `0 → V → W → M → 0` with `dim V = 0` and `IsZeroCurvature M`. -/
theorem hasNonposCurvature_iff_shortExact_dim_zero_zeroCurvature (W : 𝒞) :
    HasNonposCurvature dim ht W ↔
      ∃ (S : ShortComplex 𝒞), S.ShortExact ∧ S.X₂ = W ∧
        dim S.X₁ = 0 ∧ IsZeroCurvature dim ht S.X₃ := by
  refine ⟨HasCurvatureStructure.exists_shortExact_of_hasNonposCurvature W, ?_⟩
  rintro ⟨S, hS, rfl, hdim, hzero⟩
  exact hasNonposCurvature_of_shortExact dim ht hS
    (hasNonposCurvature_of_neg dim ht (hasNegCurvature_of_dim_eq_zero dim ht hdim))
    (hasNonposCurvature_of_zero dim ht hzero)

/-- Every object of curvature `≤ 0` has nonnegative height. -/
theorem ht_nonneg_of_nonposCurvature {W : 𝒞} (hW : HasNonposCurvature dim ht W) : 0 ≤ ht W := by
  obtain ⟨S, hS, rfl, hdim, hzero⟩ :=
    (hasNonposCurvature_iff_shortExact_dim_zero_zeroCurvature dim ht W).mp hW
  have hht := ht_shortExact dim ht hS
  rw [ht_eq_zero_of_zeroCurvature dim ht hzero, add_zero] at hht
  rw [hht]; exact ht_nonneg_of_dim_eq_zero dim ht hdim

/-- When `0 → M → E → Q → 0` is short exact and `IsZeroCurvature M`, `E` has curvature `≤ 0`
if and only if `Q` has curvature `≤ 0`. -/
theorem hasNonposCurvature_iff_of_shortExact_zeroCurvature {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (hM : IsZeroCurvature dim ht S.X₁) :
    HasNonposCurvature dim ht S.X₂ ↔ HasNonposCurvature dim ht S.X₃ := by
  refine ⟨fun hE ↦ ?_, fun hQ ↦ hasNonposCurvature_of_shortExact dim ht hS
    (hasNonposCurvature_of_zero dim ht hM) hQ⟩
  obtain ⟨Q_pos, _, i_pos, i_nonneg, _, _, hpos, hzero, hneg⟩ :=
    exists_canonicalFiltration dim ht S.X₃
  let iQ : Q_pos ⟶ S.X₃ := i_pos ≫ i_nonneg
  have hPull : (S.pull iQ).ShortExact := hS.pull iQ
  have hMonoSnd : Mono (pullback.snd iQ S.g) := pullback.snd_of_mono
  have hP_nonpos := hasNonposCurvature_of_mono dim ht (pullback.snd iQ S.g) hE
  have hht_pos_nn : 0 ≤ ht (S.pull iQ).X₂ := ht_nonneg_of_nonposCurvature dim ht hP_nonpos
  have hhtP : ht (S.pull iQ).X₂ = ht Q_pos := by
    have h1 := ht_shortExact dim ht hPull
    dsimp [ShortComplex.pull] at h1; rwa [ht_eq_zero_of_zeroCurvature dim ht hM, zero_add] at h1
  have hP0 : IsZeroCurvature dim ht (S.pull iQ).X₂ := isZeroCurvature_of_nonpos_of_ht_zero dim ht
    hP_nonpos (hhtP.trans (le_antisymm (ht_nonpos_of_posCurvature dim ht hpos)
      (hhtP ▸ hht_pos_nn)))
  have hQpos_zero : IsZeroCurvature dim ht Q_pos := by
    let eCoker : cokernel (S.pull iQ).f ≅ Q_pos :=
      (hPull.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel (S.pull iQ).f)).symm
    have := hPull.mono_f
    exact (isZeroCurvature_congr dim ht eCoker).mp
      (isZeroCurvature_cokernel_of_mono dim ht (S.pull iQ).f hM hP0)
  have := (shortExact_cokernel iQ).isIso_g_iff.mpr (isZero_of_hom_id_eq_zero
    (hom_eq_zero_of_pos_of_nonpos dim ht hpos
      (hasNonposCurvature_of_zero dim ht hQpos_zero) (𝟙 Q_pos)))
  exact (hasNonposCurvature_congr dim ht (asIso (cokernel.π iQ))).mpr
    (hasNonposCurvature_quot_pos dim ht hzero hneg)

/-- When `0 → M → E → Q → 0` is short exact and `IsZeroCurvature M`, `E` has curvature `≥ 0`
if and only if `Q` has curvature `≥ 0`. -/
theorem hasNonnegCurvature_iff_of_shortExact_zeroCurvature {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (hM : IsZeroCurvature dim ht S.X₁) :
    HasNonnegCurvature dim ht S.X₂ ↔ HasNonnegCurvature dim ht S.X₃ :=
  ⟨fun hE ↦ have := hS.epi_g; hasNonnegCurvature_of_epi dim ht S.g hE,
    fun hQ ↦ hasNonnegCurvature_of_shortExact dim ht hS (hasNonnegCurvature_of_zero dim ht hM) hQ⟩

/-- When `0 → M → E → Q → 0` is short exact and `IsZeroCurvature M`, `E` has curvature `0`
if and only if `Q` has curvature `0`. -/
theorem isZeroCurvature_iff_of_shortExact_zeroCurvature {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (hM : IsZeroCurvature dim ht S.X₁) :
    IsZeroCurvature dim ht S.X₂ ↔ IsZeroCurvature dim ht S.X₃ := by
  simp only [isZeroCurvature_iff_nonpos_and_nonneg,
    hasNonposCurvature_iff_of_shortExact_zeroCurvature dim ht hS hM,
    hasNonnegCurvature_iff_of_shortExact_zeroCurvature dim ht hS hM]

end Curvature

/-! ### 3. Categorified height functor `h`, `ext1`, and five-lemma deduction -/

section CategorifiedHeight

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞]
  (dim : 𝒞 → ℕ) (ht : 𝒞 → ℤ) [IsBanachColmezDimHt dim ht] [HasCurvatureStructure dim ht]
  {K : Type w} [Field K]

/-- Categorified height pair `(h, ext1)` on `(𝒞, dim, ht)` valued in `ModuleCat.{w'} K`. -/
class IsCategorifiedHeightFunctor (h ext1 : 𝒞ᵒᵖ ⥤ ModuleCat.{w'} K)
    [h.PreservesZeroMorphisms] [ext1.PreservesZeroMorphisms] : Prop where
  /-- `h` vanishes on curvature `0` objects. -/
  h_zeroCurvature : ∀ ⦃M : 𝒞⦄, IsZeroCurvature dim ht M → IsZero (h.obj (op M))
  /-- `ext1` vanishes on curvature `0` objects. -/
  ext1_zeroCurvature : ∀ ⦃M : 𝒞⦄, IsZeroCurvature dim ht M → IsZero (ext1.obj (op M))
  /-- `ext1` vanishes on dimension `0` objects. -/
  ext1_dim_eq_zero : ∀ ⦃V : 𝒞⦄, dim V = 0 → IsZero (ext1.obj (op V))
  /-- `h(V)` is finite-dimensional when `dim V = 0`. -/
  finite_h_of_dim_eq_zero : ∀ ⦃V : 𝒞⦄, dim V = 0 → Module.Finite K (h.obj (op V))
  /-- `finrank (h V) = ht V` when `dim V = 0`. -/
  finrank_h_of_dim_eq_zero : ∀ ⦃V : 𝒞⦄, dim V = 0 → (Module.finrank K (h.obj (op V)) : ℤ) = ht V
  /-- Every object is a quotient of a curvature `≤ 0` object by a dimension `0` subobject. -/
  exists_nonpos_presentation : ∀ (W : 𝒞),
    ∃ (S : ShortComplex 𝒞), S.ShortExact ∧ S.X₃ = W ∧ dim S.X₁ = 0 ∧ HasNonposCurvature dim ht S.X₂
  /-- Six-term exact sequence attached to any short exact sequence `S` in `𝒞`. -/
  longExact : ∀ ⦃S : ShortComplex 𝒞⦄, S.ShortExact →
    ∃ (δ : h.obj (op S.X₁) ⟶ ext1.obj (op S.X₃))
      (hw₁ : (S.op.map h).g ≫ δ = 0) (hw₂ : δ ≫ (S.op.map ext1).f = 0),
      Mono (S.op.map h).f ∧ (S.op.map h).Exact ∧ (ShortComplex.mk (S.op.map h).g δ hw₁).Exact ∧
      (ShortComplex.mk δ (S.op.map ext1).f hw₂).Exact ∧ (S.op.map ext1).Exact

variable {dim ht}

/-- Vanishing of `h(M)` when `M` has curvature `0`. -/
theorem isZero_h_of_zeroCurvature (h ext1 : 𝒞ᵒᵖ ⥤ ModuleCat.{w'} K)
    [h.PreservesZeroMorphisms] [ext1.PreservesZeroMorphisms]
    [IsCategorifiedHeightFunctor dim ht h ext1] {M : 𝒞}
    (hM : IsZeroCurvature dim ht M) : IsZero (h.obj (op M)) :=
  IsCategorifiedHeightFunctor.h_zeroCurvature (dim := dim) (ht := ht) (h := h) (ext1 := ext1) hM

/-- Vanishing of `ext1(W)` when `W` has curvature `≤ 0`. -/
theorem ext1_isZero_of_nonposCurvature (h ext1 : 𝒞ᵒᵖ ⥤ ModuleCat.{w'} K)
    [h.PreservesZeroMorphisms] [ext1.PreservesZeroMorphisms]
    [IsCategorifiedHeightFunctor dim ht h ext1] {W : 𝒞}
    (hW : HasNonposCurvature dim ht W) : IsZero (ext1.obj (op W)) := by
  obtain ⟨S, hS, rfl, hdim, hzero⟩ :=
    (hasNonposCurvature_iff_shortExact_dim_zero_zeroCurvature dim ht W).mp hW
  obtain ⟨_, _, _, _, _, _, _, hex⟩ :=
    IsCategorifiedHeightFunctor.longExact (dim := dim) (ht := ht) (h := h) (ext1 := ext1) hS
  exact hex.isZero_X₂ ((IsCategorifiedHeightFunctor.ext1_zeroCurvature
      (dim := dim) (ht := ht) (h := h) (ext1 := ext1) hzero).eq_of_src _ _)
    ((IsCategorifiedHeightFunctor.ext1_dim_eq_zero
      (dim := dim) (ht := ht) (h := h) (ext1 := ext1) hdim).eq_of_tgt _ _)

/-- Exactness of `0 → h(X₃) → h(X₂) → h(X₁) → 0` when `X₃` has curvature `≤ 0`. -/
theorem shortExact_h_of_nonposCurvature (h ext1 : 𝒞ᵒᵖ ⥤ ModuleCat.{w'} K)
    [h.PreservesZeroMorphisms] [ext1.PreservesZeroMorphisms]
    [IsCategorifiedHeightFunctor dim ht h ext1] {S : ShortComplex 𝒞} (hS : S.ShortExact)
    (h₃ : HasNonposCurvature dim ht S.X₃) : (S.op.map h).ShortExact := by
  obtain ⟨δ, hw₁, _, hmono, hex_h, hex_δ, _, _⟩ :=
    IsCategorifiedHeightFunctor.longExact (dim := dim) (ht := ht) (h := h) (ext1 := ext1) hS
  exact ShortComplex.ShortExact.mk' hex_h hmono
    (((ShortComplex.mk (S.op.map h).g δ hw₁).exact_iff_epi
      ((ext1_isZero_of_nonposCurvature h ext1 h₃).eq_of_tgt δ 0)).mp hex_δ)

/-- Rank formula `finrank (h W) = ht W` when `W` has curvature `≤ 0`. -/
theorem finrank_h_of_nonposCurvature (h ext1 : 𝒞ᵒᵖ ⥤ ModuleCat.{w'} K)
    [h.PreservesZeroMorphisms] [ext1.PreservesZeroMorphisms]
    [IsCategorifiedHeightFunctor dim ht h ext1] {W : 𝒞} (hW : HasNonposCurvature dim ht W) :
    Module.Finite K (h.obj (op W)) ∧ (Module.finrank K (h.obj (op W)) : ℤ) = ht W := by
  obtain ⟨S, hS, rfl, hdim, hzero⟩ :=
    (hasNonposCurvature_iff_shortExact_dim_zero_zeroCurvature dim ht W).mp hW
  obtain ⟨δ, hw₁, _, _, hex_h, hex_δ, _, _⟩ :=
    IsCategorifiedHeightFunctor.longExact (dim := dim) (ht := ht) (h := h) (ext1 := ext1) hS
  have hmono_g : Mono (S.op.map h).g := (ShortComplex.exact_iff_mono _
    ((isZero_h_of_zeroCurvature h ext1 hzero).eq_of_src _ _)).mp hex_h
  have hepi_g : Epi (S.op.map h).g := ((ShortComplex.mk (S.op.map h).g δ hw₁).exact_iff_epi
    ((IsCategorifiedHeightFunctor.ext1_zeroCurvature
      (dim := dim) (ht := ht) (h := h) (ext1 := ext1) hzero).eq_of_tgt _ _)).mp hex_δ
  have hiso : h.obj (op S.X₂) ≅ h.obj (op S.X₁) := @asIso _ _ _ _ (S.op.map h).g
    (@isIso_of_mono_of_epi _ _ _ _ _ (S.op.map h).g hmono_g hepi_g)
  have eLin := hiso.toLinearEquiv
  have := IsCategorifiedHeightFunctor.finite_h_of_dim_eq_zero
    (dim := dim) (ht := ht) (h := h) (ext1 := ext1) hdim
  refine ⟨Module.Finite.equiv eLin.symm, ?_⟩
  rw [eLin.finrank_eq, IsCategorifiedHeightFunctor.finrank_h_of_dim_eq_zero
    (dim := dim) (ht := ht) (h := h) (ext1 := ext1) hdim]
  have hht := ht_shortExact dim ht hS
  rw [ht_eq_zero_of_zeroCurvature dim ht hzero, add_zero] at hht; exact hht.symm

private lemma finrank_four_term_exact {A B C D : ModuleCat.{w'} K}
    (f : A ⟶ B) (g : B ⟶ C) (k : C ⟶ D) (hfg : f ≫ g = 0) (hgk : g ≫ k = 0)
    (hf : Mono f) (hk : Epi k) (hex1 : (ShortComplex.mk f g hfg).Exact)
    (hex2 : (ShortComplex.mk g k hgk).Exact)
    (hfinB : Module.Finite K B) (hfinC : Module.Finite K C) :
    Module.Finite K A ∧ Module.Finite K D ∧
      Module.finrank K A + Module.finrank K C = Module.finrank K B + Module.finrank K D := by
  have hinj := (ModuleCat.mono_iff_injective f).mp hf
  have hsurj := (ModuleCat.epi_iff_surjective k).mp hk
  have hrk2 : LinearMap.range f.hom = LinearMap.ker g.hom := hex1.moduleCat_range_eq_ker
  have hrk3 : LinearMap.range g.hom = LinearMap.ker k.hom := hex2.moduleCat_range_eq_ker
  have hB := LinearMap.finrank_range_add_finrank_ker g.hom
  have hC := LinearMap.finrank_range_add_finrank_ker k.hom
  rw [← hrk2, LinearMap.finrank_range_of_inj hinj] at hB
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← hrk3] at hC
  exact ⟨Module.Finite.equiv (LinearEquiv.ofInjective f.hom hinj).symm,
    Module.Finite.of_surjective k.hom hsurj, by omega⟩

/-- General rank formula `finrank (h W) = ht W + finrank (ext1 W)`. -/
theorem finrank_h_eq_ht_add_finrank_ext1 (h ext1 : 𝒞ᵒᵖ ⥤ ModuleCat.{w'} K)
    [h.PreservesZeroMorphisms] [ext1.PreservesZeroMorphisms]
    [IsCategorifiedHeightFunctor dim ht h ext1] (W : 𝒞) :
    Module.Finite K (h.obj (op W)) ∧ Module.Finite K (ext1.obj (op W)) ∧
      (Module.finrank K (h.obj (op W)) : ℤ) = ht W + (Module.finrank K (ext1.obj (op W)) : ℤ) := by
  obtain ⟨S, hS, rfl, hdim1, hnonpos2⟩ := IsCategorifiedHeightFunctor.exists_nonpos_presentation
    (dim := dim) (ht := ht) (h := h) (ext1 := ext1) W
  obtain ⟨δ, hw₁, hw₂, hmono, hex_h, hex_δ, hex_δ', _⟩ :=
    IsCategorifiedHeightFunctor.longExact (dim := dim) (ht := ht) (h := h) (ext1 := ext1) hS
  have hepi_δ : Epi δ := ((ShortComplex.mk δ (S.op.map ext1).f hw₂).exact_iff_epi
    ((ext1_isZero_of_nonposCurvature h ext1 hnonpos2).eq_of_tgt _ _)).mp hex_δ'
  have hfin1 := IsCategorifiedHeightFunctor.finite_h_of_dim_eq_zero
    (dim := dim) (ht := ht) (h := h) (ext1 := ext1) hdim1
  have hrk1 := IsCategorifiedHeightFunctor.finrank_h_of_dim_eq_zero
    (dim := dim) (ht := ht) (h := h) (ext1 := ext1) hdim1
  obtain ⟨hfin2, hrk2⟩ := finrank_h_of_nonposCurvature h ext1 hnonpos2
  obtain ⟨hfin3, hfin_ext3, hsum⟩ := finrank_four_term_exact (S.op.map h).f (S.op.map h).g δ
    (S.op.map h).zero hw₁ hmono hepi_δ hex_h hex_δ hfin2 hfin1
  have hht := ht_shortExact dim ht hS
  change Module.finrank K (h.obj (op S.X₃)) + Module.finrank K (h.obj (op S.X₁)) =
    Module.finrank K (h.obj (op S.X₂)) + Module.finrank K (ext1.obj (op S.X₃)) at hsum
  refine ⟨hfin3, hfin_ext3, ?_⟩; omega

/-- Exactness of `h(Z) → h(Y) → h(X)` when `X → Y → Z` is exact and `Y`, `Z`, and `cokernel g`
have curvature `≤ 0`. -/
theorem exact_h_of_exact_nonpos (h ext1 : 𝒞ᵒᵖ ⥤ ModuleCat.{w'} K)
    [h.PreservesZeroMorphisms] [ext1.PreservesZeroMorphisms]
    [IsCategorifiedHeightFunctor dim ht h ext1] {X Y Z : 𝒞}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0) (hex : (ShortComplex.mk f g hfg).Exact)
    (hY : HasNonposCurvature dim ht Y) (hZ : HasNonposCurvature dim ht Z)
    (hcok : HasNonposCurvature dim ht (cokernel g)) :
    (ShortComplex.mk (h.map g.op) (h.map f.op)
      (by rw [← h.map_comp, ← op_comp, hfg, op_zero, h.map_zero])).Exact := by
  have hS_im := shortExact_h_of_nonposCurvature h ext1 (shortExact_image_cokernel g) hcok
  have hS_ker := shortExact_h_of_nonposCurvature h ext1 (shortExact_kernel_factorThruImage g)
    (hasNonposCurvature_of_mono dim ht (Limits.image.ι g) hZ)
  have := hex.epi_kernelLift
  have hS_lift := shortExact_h_of_nonposCurvature h ext1
    (shortExact_kernel (kernel.lift g f hfg)) (hasNonposCurvature_of_mono dim ht (kernel.ι g) hY)
  have hrange : LinearMap.range (h.map g.op).hom =
      LinearMap.range (h.map (Limits.factorThruImage g).op).hom := by
    rw [show h.map g.op = h.map (Limits.image.ι g).op ≫ h.map (Limits.factorThruImage g).op by
      rw [← h.map_comp, ← op_comp, Limits.image.fac]]
    exact LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp hS_im.epi_g))
  have hker : LinearMap.ker (h.map f.op).hom = LinearMap.ker (h.map (kernel.ι g).op).hom := by
    rw [show h.map f.op = h.map (kernel.ι g).op ≫ h.map (kernel.lift g f hfg).op by
      rw [← h.map_comp, ← op_comp, kernel.lift_ι]]
    exact LinearMap.ker_comp_of_ker_eq_bot _
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective _).mp hS_lift.mono_f))
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]; dsimp
  rw [hrange, hker]; exact hS_ker.exact.moduleCat_range_eq_ker

/-- Five-lemma height deduction: given a morphism `φ : A ⟶ B` of exact five-term sequences of
curvature `≤ 0` objects (with curvature `≤ 0` final cokernels) whose outer four `h`-maps are
isomorphisms, the middle objects have equal height. -/
theorem ht_eq_of_fiveLemma_h (h ext1 : 𝒞ᵒᵖ ⥤ ModuleCat.{w'} K)
    [h.PreservesZeroMorphisms] [ext1.PreservesZeroMorphisms]
    [IsCategorifiedHeightFunctor dim ht h ext1] {A B : ComposableArrows 𝒞 4}
    (hA : A.Exact) (hB : B.Exact) (φ : A ⟶ B)
    (hAnp : ∀ i, HasNonposCurvature dim ht (A.obj i))
    (hBnp : ∀ i, HasNonposCurvature dim ht (B.obj i))
    (hAcok : HasNonposCurvature dim ht (cokernel (A.map' 3 4)))
    (hBcok : HasNonposCurvature dim ht (cokernel (B.map' 3 4)))
    (h0 : IsIso (h.map (φ.app 0).op)) (h1 : IsIso (h.map (φ.app 1).op))
    (h3 : IsIso (h.map (φ.app 3).op)) (h4 : IsIso (h.map (φ.app 4).op)) :
    ht (A.obj 2) = ht (B.obj 2) := by
  let revH (X : ComposableArrows 𝒞 4) : ComposableArrows (ModuleCat.{w'} K) 4 :=
    ComposableArrows.mk₄ (h.map (X.map' 3 4).op) (h.map (X.map' 2 3).op)
      (h.map (X.map' 1 2).op) (h.map (X.map' 0 1).op)
  have hex_rev (X : ComposableArrows 𝒞 4) (hX : X.Exact)
      (hXnp : ∀ i, HasNonposCurvature dim ht (X.obj i))
      (hXcok : HasNonposCurvature dim ht (cokernel (X.map' 3 4))) : (revH X).Exact := by
    have hck (k : ℕ) (hk : k + 2 < 5) (hnp : HasNonposCurvature dim ht (X.obj ⟨k + 2, hk⟩)) :
        HasNonposCurvature dim ht (cokernel (X.map' k (k + 1))) :=
      @hasNonposCurvature_of_mono _ _ _ dim ht _ _ _ _
        (cokernel.desc _ _ (hX.toIsComplex.zero k)) (hX.exact k).mono_cokernelDesc hnp
    refine ⟨⟨fun i hi ↦ by
      rcases i with _ | _ | _ | i
      · change h.map (X.map' 3 4).op ≫ h.map (X.map' 2 3).op = 0
        rw [← h.map_comp, ← op_comp, hX.toIsComplex.zero 2, op_zero, h.map_zero]
      · change h.map (X.map' 2 3).op ≫ h.map (X.map' 1 2).op = 0
        rw [← h.map_comp, ← op_comp, hX.toIsComplex.zero 1, op_zero, h.map_zero]
      · change h.map (X.map' 1 2).op ≫ h.map (X.map' 0 1).op = 0
        rw [← h.map_comp, ← op_comp, hX.toIsComplex.zero 0, op_zero, h.map_zero]
      · omega⟩, fun i hi ↦ ?_⟩
    rcases i with _ | _ | _ | i
    · exact exact_h_of_exact_nonpos h ext1 _ _ (hX.toIsComplex.zero 2) (hX.exact 2)
        (hXnp 3) (hXnp 4) hXcok
    · exact exact_h_of_exact_nonpos h ext1 _ _ (hX.toIsComplex.zero 1) (hX.exact 1)
        (hXnp 2) (hXnp 3) (hck 2 (by omega) (hXnp 4))
    · exact exact_h_of_exact_nonpos h ext1 _ _ (hX.toIsComplex.zero 0) (hX.exact 0)
        (hXnp 1) (hXnp 2) (hck 1 (by omega) (hXnp 3))
    · omega
  have hnat (i j : Fin 5) (hij : i ≤ j) :
      h.map (B.map' i j).op ≫ h.map (φ.app i).op = h.map (φ.app j).op ≫ h.map (A.map' i j).op := by
    rw [← h.map_comp, ← h.map_comp, ← op_comp, ← op_comp]
    congr 2; exact (φ.naturality (homOfLE hij)).symm
  let ψ : revH B ⟶ revH A := ComposableArrows.homMk₄ (h.map (φ.app 4).op)
    (h.map (φ.app 3).op) (h.map (φ.app 2).op) (h.map (φ.app 1).op) (h.map (φ.app 0).op)
    (hnat 3 4 (by decide)) (hnat 2 3 (by decide)) (hnat 1 2 (by decide)) (hnat 0 1 (by decide))
  have h2 : IsIso (h.map (φ.app 2).op) := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (hex_rev B hB hBnp hBcok) (hex_rev A hA hAnp hAcok) ψ
    (by dsimp [ψ]; exact IsIso.epi_of_iso _) h3 h1 (by dsimp [ψ]; exact IsIso.mono_of_iso _)
  obtain ⟨_, hrkA⟩ := finrank_h_of_nonposCurvature h ext1 (hAnp 2)
  obtain ⟨_, hrkB⟩ := finrank_h_of_nonposCurvature h ext1 (hBnp 2)
  rw [← hrkA, ← hrkB, (asIso (h.map (φ.app 2).op)).toLinearEquiv.finrank_eq]

end CategorifiedHeight

/-! ### 4. Concrete nontrivial witnesses -/

section Witnesses

open ZeroObject

private lemma fgRat_finrank_shortExact {S : ShortComplex (FGModuleCat.{0} ℚ)} (hS : S.ShortExact) :
    Module.finrank ℚ S.X₂ = Module.finrank ℚ S.X₁ + Module.finrank ℚ S.X₃ := by
  have := hS.mono_f; have := hS.epi_g
  let Sm := S.map (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))
  have : Module.Finite ℚ Sm.X₂ := S.X₂.property
  have hSm : Sm.ShortExact := hS.map (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))
  have hinj := (ModuleCat.mono_iff_injective Sm.f).mp hSm.mono_f
  have hsurj := (ModuleCat.epi_iff_surjective Sm.g).mp hSm.epi_g
  have hker := hSm.exact.moduleCat_range_eq_ker
  have hsum := LinearMap.finrank_range_add_finrank_ker Sm.g.hom
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, ← hker,
    LinearMap.finrank_range_of_inj hinj] at hsum
  exact hsum.symm.trans (add_comm _ _)

private lemma fgRat_isZero_of_finrank_eq_zero {V : FGModuleCat.{0} ℚ}
    (h : Module.finrank ℚ V = 0) : IsZero V := by
  have : Subsingleton V := Module.finrank_zero_iff.mp h
  refine (IsZero.iff_id_eq_zero V).mpr ?_
  ext x; exact Subsingleton.elim _ _

private lemma fgRat_finrank_eq_zero_of_isZero {V : FGModuleCat.{0} ℚ} (hV : IsZero V) :
    Module.finrank ℚ V = 0 := by
  have : Subsingleton V := ⟨fun a b ↦ by
    have hid : (𝟙 V : V ⟶ V) = 0 := (IsZero.iff_id_eq_zero V).mp hV
    have ha := congr_arg (fun f : V ⟶ V ↦ f.hom a) hid
    have hb := congr_arg (fun f : V ⟶ V ↦ f.hom b) hid
    simpa using ha.trans hb.symm⟩
  exact Module.finrank_zero_of_subsingleton

private lemma fgRat_not_isZero_rat : ¬ IsZero (FGModuleCat.of ℚ ℚ) := by
  intro h
  have h1 : (𝟙 (FGModuleCat.of ℚ ℚ) : FGModuleCat.of ℚ ℚ ⟶ FGModuleCat.of ℚ ℚ) = 0 :=
    (IsZero.iff_id_eq_zero _).mp h
  have h2 : (1 : ℚ) = 0 := by
    simpa using congr_arg (fun f : FGModuleCat.of ℚ ℚ ⟶ _ ↦ f.hom (1 : ℚ)) h1
  exact one_ne_zero h2

private lemma graded_isZero_iff {β : Type} {C : Type u} [Category.{v} C] [Abelian C]
    (X : GradedObject β C) : IsZero X ↔ ∀ i, IsZero (X i) := by
  simp only [IsZero.iff_id_eq_zero]
  exact ⟨fun h i ↦ congr_fun h i, fun h ↦ funext h⟩

private noncomputable def fgRatDualFunctor : (FGModuleCat.{0} ℚ)ᵒᵖ ⥤ ModuleCat.{0} ℚ where
  obj V := ModuleCat.of ℚ (Module.Dual ℚ V.unop)
  map f := ModuleCat.ofHom f.unop.hom.hom.dualMap
  map_id _ := by ext φ x; rfl
  map_comp _ _ := by ext φ x; rfl

private instance : fgRatDualFunctor.PreservesZeroMorphisms :=
  ⟨fun X Y ↦ by
    ext (φ : Module.Dual ℚ X.unop)
    exact LinearMap.ext fun x ↦ by
      change φ ((0 : Y.unop ⟶ X.unop).hom.hom x) = 0
      simp⟩

private lemma fgRatDualFunctor_shortExact {S : ShortComplex (FGModuleCat.{0} ℚ)}
    (hS : S.ShortExact) : (S.op.map fgRatDualFunctor).ShortExact := by
  have := hS.mono_f; have := hS.epi_g
  let Sm := S.map (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))
  have hSm : Sm.ShortExact := hS.map (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))
  have hinj := (ModuleCat.mono_iff_injective Sm.f).mp hSm.mono_f
  have hsurj := (ModuleCat.epi_iff_surjective Sm.g).mp hSm.epi_g
  have hker := hSm.exact.moduleCat_range_eq_ker
  obtain ⟨s, hs⟩ := Sm.g.hom.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  obtain ⟨r, hr⟩ := Sm.f.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hmono : Mono (S.op.map fgRatDualFunctor).f := by
    rw [ModuleCat.mono_iff_injective]
    intro (φ₁ : Module.Dual ℚ S.X₃) (φ₂ : Module.Dual ℚ S.X₃) hφ
    refine LinearMap.ext fun c ↦ ?_
    have h1 : φ₁ (Sm.g.hom (s c)) = φ₂ (Sm.g.hom (s c)) := LinearMap.congr_fun hφ (s c)
    rwa [show Sm.g.hom (s c) = c from LinearMap.congr_fun hs c] at h1
  have hepi : Epi (S.op.map fgRatDualFunctor).g := by
    rw [ModuleCat.epi_iff_surjective]
    intro (ψ : Module.Dual ℚ S.X₁)
    refine ⟨ψ.comp r, LinearMap.ext fun a ↦ ?_⟩
    change ψ (r (Sm.f.hom a)) = ψ a
    rw [show r (Sm.f.hom a) = a from LinearMap.congr_fun hr a]
  have hex : (S.op.map fgRatDualFunctor).Exact := by
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    ext (φ : Module.Dual ℚ S.X₂)
    constructor
    · rintro ⟨(ψ : Module.Dual ℚ S.X₃), rfl⟩; rw [LinearMap.mem_ker]
      refine LinearMap.ext fun a ↦ ?_
      change ψ (Sm.g.hom (Sm.f.hom a)) = 0
      have h0 : Sm.g.hom (Sm.f.hom a) = 0 := congr_arg (fun m : Sm.X₁ ⟶ Sm.X₃ ↦ m.hom a) Sm.zero
      rw [h0, map_zero]
    · intro hφ
      have hφ' : φ.comp Sm.f.hom = 0 := hφ
      refine ⟨φ.comp s, LinearMap.ext fun (b : Sm.X₂) ↦ ?_⟩
      change φ (s (Sm.g.hom b)) = φ b
      have hmem : b - s (Sm.g.hom b) ∈ LinearMap.ker Sm.g.hom := by
        rw [LinearMap.mem_ker, map_sub,
          show Sm.g.hom (s (Sm.g.hom b)) = Sm.g.hom b from LinearMap.congr_fun hs (Sm.g.hom b),
          sub_self]
      rw [← hker] at hmem; obtain ⟨a, ha⟩ := hmem
      have h0 : φ (b - s (Sm.g.hom b)) = 0 := by rw [← ha]; exact LinearMap.congr_fun hφ' a
      rw [map_sub, sub_eq_zero] at h0; exact h0.symm
  exact ShortComplex.ShortExact.mk' hex hmono hepi

/-- Concrete nontrivial witness of `IsBanachColmezDimHt`, `HasCurvatureStructure`, and
`IsCategorifiedHeightFunctor` on the abelian category `GradedObject (Fin 2) (FGModuleCat ℚ)`, with
genuinely nontrivial objects of negative curvature and zero curvature. -/
theorem ratDualCategorifiedHeight_witness :
    ∃ (dim : GradedObject (Fin 2) (FGModuleCat.{0} ℚ) → ℕ)
      (ht : GradedObject (Fin 2) (FGModuleCat.{0} ℚ) → ℤ)
      (_ : IsBanachColmezDimHt dim ht) (_ : HasCurvatureStructure dim ht)
      (h ext1 : (GradedObject (Fin 2) (FGModuleCat.{0} ℚ))ᵒᵖ ⥤ ModuleCat.{0} ℚ)
      (_ : h.PreservesZeroMorphisms) (_ : ext1.PreservesZeroMorphisms)
      (_ : IsCategorifiedHeightFunctor dim ht h ext1)
      (W_neg W_zero : GradedObject (Fin 2) (FGModuleCat.{0} ℚ)),
      ¬ IsZero W_neg ∧ ¬ IsZero W_zero ∧
      HasNegCurvature dim ht W_neg ∧ ¬ IsZeroCurvature dim ht W_neg ∧
      IsZeroCurvature dim ht W_zero ∧ ¬ HasNegCurvature dim ht W_zero ∧
      Module.finrank ℚ (h.obj (op W_neg)) = 1 ∧ IsZero (h.obj (op W_zero)) := by
  let dim : GradedObject (Fin 2) (FGModuleCat.{0} ℚ) → ℕ := fun X ↦ Module.finrank ℚ (X 1)
  let ht : GradedObject (Fin 2) (FGModuleCat.{0} ℚ) → ℤ := fun X ↦ (Module.finrank ℚ (X 0) : ℤ)
  have hDimHt : IsBanachColmezDimHt dim ht :=
    { rk_congr := fun _ _ e ↦
        (FGModuleCat.isoToLinearEquiv ((GradedObject.eval 1).mapIso e)).finrank_eq
      deg_congr := fun _ _ e ↦ congr_arg Nat.cast
        (FGModuleCat.isoToLinearEquiv ((GradedObject.eval 0).mapIso e)).finrank_eq
      rk_shortExact := fun _ hS ↦
        have := hS.mono_f; have := hS.epi_g
        fgRat_finrank_shortExact (hS.map (GradedObject.eval 1))
      deg_shortExact := fun _ hS ↦ by
        have := hS.mono_f; have := hS.epi_g
        dsimp [ht]; exact_mod_cast fgRat_finrank_shortExact (hS.map (GradedObject.eval 0))
      deg_pos_of_rk_eq_zero := fun X hdim hnz ↦ by
        have h1 : IsZero (X 1) := fgRat_isZero_of_finrank_eq_zero hdim
        have h0 : ¬ IsZero (X 0) := fun hz0 ↦ hnz ((graded_isZero_iff X).mpr fun i ↦ by
          fin_cases i; exacts [hz0, h1])
        have hne : Module.finrank ℚ (X 0) ≠ 0 := fun h ↦ h0 (fgRat_isZero_of_finrank_eq_zero h)
        dsimp [ht]; exact_mod_cast Nat.pos_of_ne_zero hne }
  let mk01 (A B : FGModuleCat.{0} ℚ) : GradedObject (Fin 2) (FGModuleCat.{0} ℚ)
    | 0 => A
    | 1 => B
  let hCurv : HasCurvatureStructure dim ht :=
    { hasPosCurvature := fun X ↦ IsZero X
      isZeroCurvature := fun X ↦ IsZero (X 0)
      hasNegCurvature := fun X ↦ IsZero (X 1)
      hasNonposCurvature := fun _ ↦ True
      hasNonnegCurvature := fun X ↦ IsZero (X 0)
      hasNonnegCurvature_of_pos := fun X h ↦ (graded_isZero_iff X).mp h 0
      hasNonposCurvature_of_zero := fun _ _ ↦ trivial
      hasNonnegCurvature_of_zero := fun _ h ↦ h
      hasNonposCurvature_of_neg := fun _ _ ↦ trivial
      isZeroCurvature_congr := fun _ _ e ↦
        ⟨fun h ↦ h.of_iso ((GradedObject.eval 0).mapIso e).symm,
          fun h ↦ h.of_iso ((GradedObject.eval 0).mapIso e)⟩
      hom_eq_zero_of_pos_of_nonpos := fun _ _ h _ f ↦ h.eq_of_src f 0
      hom_eq_zero_of_nonneg_of_neg := fun _ _ h0 h1 f ↦ funext fun i ↦ by
        fin_cases i
        · exact h0.eq_of_src (f 0) 0
        · exact h1.eq_of_tgt (f 1) 0
      hasNonposCurvature_of_mono := fun _ _ _ _ _ ↦ trivial
      hasNegCurvature_of_mono := fun _ _ i _ hW ↦
        have : Mono (i 1) := (GradedObject.eval 1).map_mono i
        IsZero.of_mono (i 1) hW
      hasNonnegCurvature_of_epi := fun _ _ p _ hW ↦
        have : Epi (p 0) := (GradedObject.eval 0).map_epi p
        IsZero.of_epi (p 0) hW
      hasPosCurvature_of_epi := fun _ _ p _ hW ↦ IsZero.of_epi p hW
      hasNonposCurvature_of_shortExact := fun _ _ _ _ ↦ trivial
      hasNonnegCurvature_of_shortExact := fun _ hS h₁ h₃ ↦
        have := hS.mono_f; have := hS.epi_g
        (hS.map (GradedObject.eval 0)).exact.isZero_of_both_isZero h₁ h₃
      isZeroCurvature_cokernel_of_mono := fun _ _ i _ _ hP ↦
        have : Epi ((cokernel.π i) 0) := (GradedObject.eval 0).map_epi (cokernel.π i)
        IsZero.of_epi ((cokernel.π i) 0) hP
      ht_eq_zero_of_zeroCurvature := fun _ hW ↦ by
        dsimp [ht]; exact_mod_cast fgRat_finrank_eq_zero_of_isZero hW
      ht_pos_of_negCurvature := fun X h1 hnz ↦ by
        have h0 : ¬ IsZero (X 0) := fun hz0 ↦ hnz ((graded_isZero_iff X).mpr fun i ↦ by
          fin_cases i; exacts [hz0, h1])
        have hne : Module.finrank ℚ (X 0) ≠ 0 := fun h ↦ h0 (fgRat_isZero_of_finrank_eq_zero h)
        dsimp [ht]; exact_mod_cast Nat.pos_of_ne_zero hne
      ht_nonpos_of_posCurvature := fun X hW ↦ by
        have h0 : Module.finrank ℚ (X 0) = 0 :=
          fgRat_finrank_eq_zero_of_isZero ((graded_isZero_iff X).mp hW 0)
        dsimp [ht]; exact le_of_eq (by exact_mod_cast h0)
      exists_canonicalFiltration := fun W ↦ by
        let W_pos : GradedObject (Fin 2) (FGModuleCat.{0} ℚ) := 0
        let W_nn : GradedObject (Fin 2) (FGModuleCat.{0} ℚ) := mk01 0 (W 1)
        let i_pos : W_pos ⟶ W_nn := 0
        let i_nn : W_nn ⟶ W := fun
          | 0 => (0 : (0 : FGModuleCat.{0} ℚ) ⟶ W 0)
          | 1 => 𝟙 (W 1)
        have hM1 : Mono i_pos := ⟨fun _ _ _ ↦ (isZero_zero _).eq_of_tgt _ _⟩
        have hM2 : Mono i_nn := GradedObject.mono_of_mono_apply i_nn fun
          | 0 => ⟨fun _ _ _ ↦ (isZero_zero _).eq_of_tgt _ _⟩
          | 1 => inferInstance
        have hcok1 : IsZero ((cokernel i_pos) 0) :=
          have : Epi ((cokernel.π i_pos) 0) := (GradedObject.eval 0).map_epi (cokernel.π i_pos)
          IsZero.of_epi ((cokernel.π i_pos) 0) (isZero_zero _)
        have hcok2 : IsZero ((cokernel i_nn) 1) := by
          have hπ1 : (cokernel.π i_nn) 1 = 0 := by
            simpa [i_nn] using congr_fun (cokernel.condition i_nn) 1
          have : Epi ((cokernel.π i_nn) 1) := (GradedObject.eval 1).map_epi (cokernel.π i_nn)
          exact isZero_of_hom_id_eq_zero ((cancel_epi ((cokernel.π i_nn) 1)).mp (by simp [hπ1]))
        exact ⟨W_pos, W_nn, i_pos, i_nn, hM1, hM2, isZero_zero _, hcok1, hcok2⟩
      exists_shortExact_of_hasNonposCurvature := fun W _ ↦ by
        let W0 : GradedObject (Fin 2) (FGModuleCat.{0} ℚ) := mk01 (W 0) 0
        let W1 : GradedObject (Fin 2) (FGModuleCat.{0} ℚ) := mk01 0 (W 1)
        let f : W0 ⟶ W := fun | 0 => 𝟙 (W 0) | 1 => 0
        let g : W ⟶ W1 := fun | 0 => 0 | 1 => 𝟙 (W 1)
        have hfg : f ≫ g = 0 := funext fun | 0 => by simp [f, g] | 1 => by simp [f, g]
        have hMf : Mono f := GradedObject.mono_of_mono_apply f fun
          | 0 => inferInstance
          | 1 => ⟨fun _ _ _ ↦ (isZero_zero _).eq_of_tgt _ _⟩
        have hEg : Epi g := ⟨fun _ _ h ↦ funext fun
          | 0 => (isZero_zero _).eq_of_src _ _
          | 1 => by simpa [g] using congr_fun h 1⟩
        have hEx : (ShortComplex.mk f g hfg).Exact :=
          ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι _ _
            (fun k _ ↦ fun | 0 => k 0 | 1 => 0)
            (fun k hk ↦ funext fun
              | 0 => Category.comp_id (k 0)
              | 1 => by simpa [f, g] using (congr_fun hk 1).symm)
            (fun _ _ _ hb ↦ funext fun
              | 0 => by
                have h0 := congr_fun hb 0
                change _ ≫ 𝟙 (W 0) = _ at h0
                simpa using h0
              | 1 => (isZero_zero _).eq_of_tgt _ _))
        exact ⟨ShortComplex.mk f g hfg, ShortComplex.ShortExact.mk' hEx hMf hEg, rfl,
          fgRat_finrank_eq_zero_of_isZero (isZero_zero _), isZero_zero _⟩ }
  let hFun : (GradedObject (Fin 2) (FGModuleCat.{0} ℚ))ᵒᵖ ⥤ ModuleCat.{0} ℚ :=
    (GradedObject.eval 0).op ⋙ fgRatDualFunctor
  let ext1Fun : (GradedObject (Fin 2) (FGModuleCat.{0} ℚ))ᵒᵖ ⥤ ModuleCat.{0} ℚ :=
    (Functor.const _).obj (0 : ModuleCat.{0} ℚ)
  have hP0 : hFun.PreservesZeroMorphisms := ⟨fun X Y ↦ by
    ext (φ : Module.Dual ℚ (X.unop 0))
    exact LinearMap.ext fun x ↦ by
      change φ ((0 : Y.unop 0 ⟶ X.unop 0).hom.hom x) = 0
      simp⟩
  have hE0 : ext1Fun.PreservesZeroMorphisms := ⟨fun _ _ ↦ (isZero_zero _).eq_of_tgt _ _⟩
  have hCat : IsCategorifiedHeightFunctor dim ht hFun ext1Fun :=
    { h_zeroCurvature := fun M hM ↦ by
        refine (IsZero.iff_id_eq_zero _).mpr ?_
        ext (φ : Module.Dual ℚ (M 0))
        refine LinearMap.ext fun x ↦ ?_
        have hid : (𝟙 (M 0) : M 0 ⟶ M 0) = 0 := (IsZero.iff_id_eq_zero _).mp hM
        have hx : x = 0 := by simpa using congr_arg (fun m : M 0 ⟶ M 0 ↦ m.hom x) hid
        change φ x = 0
        rw [hx, map_zero]
      ext1_zeroCurvature := fun _ _ ↦ isZero_zero _
      ext1_dim_eq_zero := fun _ _ ↦ isZero_zero _
      finite_h_of_dim_eq_zero := fun V _ ↦
        inferInstanceAs (Module.Finite ℚ (Module.Dual ℚ (V 0)))
      finrank_h_of_dim_eq_zero := fun V _ ↦ by
        dsimp [hFun, fgRatDualFunctor, ht]
        exact_mod_cast Subspace.dual_finrank_eq (K := ℚ) (V := V 0)
      exists_nonpos_presentation := fun W ↦ by
        let Z : GradedObject (Fin 2) (FGModuleCat.{0} ℚ) := 0
        have hM : Mono (0 : Z ⟶ W) := ⟨fun _ _ _ ↦ (isZero_zero _).eq_of_tgt _ _⟩
        have hS : (ShortComplex.mk (0 : Z ⟶ W) (𝟙 W) (by simp)).ShortExact :=
          ShortComplex.ShortExact.mk'
            (((ShortComplex.mk (0 : Z ⟶ W) (𝟙 W) (by simp)).exact_iff_mono
              ((isZero_zero _).eq_of_src _ _)).mpr inferInstance) hM inferInstance
        exact ⟨_, hS, rfl, dim_eq_zero_of_isZero dim ht (isZero_zero _), trivial⟩
      longExact := fun S hS ↦ by
        have := hS.mono_f; have := hS.epi_g
        have hSh := fgRatDualFunctor_shortExact (hS.map (GradedObject.eval 0))
        refine ⟨0, comp_zero, zero_comp, hSh.mono_f, hSh.exact,
          (ShortComplex.exact_iff_epi _ rfl).mpr hSh.epi_g,
          (ShortComplex.exact_iff_mono _ rfl).mpr ⟨fun _ _ _ ↦ (isZero_zero _).eq_of_tgt _ _⟩,
          ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)⟩ }
  let Q : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  let W_neg : GradedObject (Fin 2) (FGModuleCat.{0} ℚ) := mk01 Q 0
  let W_zero : GradedObject (Fin 2) (FGModuleCat.{0} ℚ) := mk01 0 Q
  refine ⟨dim, ht, hDimHt, hCurv, hFun, ext1Fun, hP0, hE0, hCat, W_neg, W_zero,
    fun h ↦ fgRat_not_isZero_rat ((graded_isZero_iff W_neg).mp h 0),
    fun h ↦ fgRat_not_isZero_rat ((graded_isZero_iff W_zero).mp h 1),
    isZero_zero _, fun h ↦ fgRat_not_isZero_rat h,
    isZero_zero _, fun h ↦ fgRat_not_isZero_rat h, ?_,
    isZero_h_of_zeroCurvature (dim := dim) (ht := ht) hFun ext1Fun (isZero_zero _)⟩
  change Module.finrank ℚ (Module.Dual ℚ ℚ) = 1
  rw [Subspace.dual_finrank_eq, Module.finrank_self]

/-- Sharpness witness for `PadicHodge.isZeroCurvature_of_nonneg_of_ht_zero`: on `FGModuleCat ℚ`,
there exist `(dim, ht)` satisfying `IsBanachColmezDimHt` and `HasCurvatureStructure` together
with a nonzero object `W` having curvature `> 0` (hence `≥ 0`) and `ht W = 0`, yet not having
curvature `0`. -/
theorem exists_nonneg_ht_zero_not_zeroCurvature :
    ∃ (dim : FGModuleCat.{0} ℚ → ℕ) (ht : FGModuleCat.{0} ℚ → ℤ)
      (_ : IsBanachColmezDimHt dim ht) (_ : HasCurvatureStructure dim ht)
      (W : FGModuleCat.{0} ℚ),
      ¬ IsZero W ∧ HasPosCurvature dim ht W ∧ HasNonnegCurvature dim ht W ∧
      ht W = 0 ∧ ¬ IsZeroCurvature dim ht W := by
  let dim : FGModuleCat.{0} ℚ → ℕ := fun V ↦ Module.finrank ℚ V
  let ht : FGModuleCat.{0} ℚ → ℤ := fun _ ↦ 0
  have hDimHt : IsBanachColmezDimHt dim ht :=
    { rk_congr := fun _ _ e ↦ (FGModuleCat.isoToLinearEquiv e).finrank_eq
      deg_congr := fun _ _ _ ↦ rfl
      rk_shortExact := fun _ hS ↦ fgRat_finrank_shortExact hS
      deg_shortExact := fun _ _ ↦ rfl
      deg_pos_of_rk_eq_zero := fun _ hdim hnz ↦ (hnz (fgRat_isZero_of_finrank_eq_zero hdim)).elim }
  let hCurv : HasCurvatureStructure dim ht :=
    { hasPosCurvature := fun _ ↦ True
      isZeroCurvature := fun V ↦ IsZero V
      hasNegCurvature := fun V ↦ IsZero V
      hasNonposCurvature := fun V ↦ IsZero V
      hasNonnegCurvature := fun _ ↦ True
      hasNonnegCurvature_of_pos := fun _ _ ↦ trivial
      hasNonposCurvature_of_zero := fun _ h ↦ h
      hasNonnegCurvature_of_zero := fun _ _ ↦ trivial
      hasNonposCurvature_of_neg := fun _ h ↦ h
      isZeroCurvature_congr := fun _ _ e ↦ ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩
      hom_eq_zero_of_pos_of_nonpos := fun _ _ _ hW' f ↦ hW'.eq_of_tgt f 0
      hom_eq_zero_of_nonneg_of_neg := fun _ _ _ hW' f ↦ hW'.eq_of_tgt f 0
      hasNonposCurvature_of_mono := fun _ _ i _ hW ↦ IsZero.of_mono i hW
      hasNegCurvature_of_mono := fun _ _ i _ hW ↦ IsZero.of_mono i hW
      hasNonnegCurvature_of_epi := fun _ _ _ _ _ ↦ trivial
      hasPosCurvature_of_epi := fun _ _ _ _ _ ↦ trivial
      hasNonposCurvature_of_shortExact := fun _ hS h₁ h₃ ↦ hS.exact.isZero_of_both_isZero h₁ h₃
      hasNonnegCurvature_of_shortExact := fun _ _ _ _ ↦ trivial
      isZeroCurvature_cokernel_of_mono := fun _ _ i _ _ hP ↦ IsZero.of_epi (cokernel.π i) hP
      ht_eq_zero_of_zeroCurvature := fun _ _ ↦ rfl
      ht_pos_of_negCurvature := fun _ h hnz ↦ (hnz h).elim
      ht_nonpos_of_posCurvature := fun _ _ ↦ le_rfl
      exists_canonicalFiltration := fun W ↦ by
        have hz : IsZero (cokernel (𝟙 W)) :=
          (shortExact_cokernel (𝟙 W)).isIso_f_iff.mp inferInstance
        exact ⟨W, W, 𝟙 W, 𝟙 W, inferInstance, inferInstance, trivial, hz, hz⟩
      exists_shortExact_of_hasNonposCurvature := fun W hW ↦ by
        have hS : (ShortComplex.mk (0 : W ⟶ W) (0 : W ⟶ W) comp_zero).ShortExact :=
          ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ hW)
            ⟨fun _ _ _ ↦ hW.eq_of_tgt _ _⟩ ⟨fun _ _ _ ↦ hW.eq_of_src _ _⟩
        exact ⟨_, hS, rfl, dim_eq_zero_of_isZero dim ht hW, hW⟩ }
  exact ⟨dim, ht, hDimHt, hCurv, FGModuleCat.of ℚ ℚ,
    fgRat_not_isZero_rat, trivial, trivial, rfl, fgRat_not_isZero_rat⟩

end Witnesses

end PadicHodge
