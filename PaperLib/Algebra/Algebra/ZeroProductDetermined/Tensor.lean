module

public import PaperLib.Algebra.Algebra.ZeroProductDetermined.Basic

import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Universal Vector-Valued and Tensor Product Characterizations of 2-zpd and zLpd Algebras

This module develops the tensor-product and universal vector-valued characterizations of two-sided
zero product determined (2-zpd) and zero Lie product determined (zLpd) unital associative algebras
over a commutative ring or field:

1. **Zero-product and Lie-commuting tensor submodules**: the submodules
   `PaperLib.Algebra.zeroProductTensorSubmodule` (`(A ⊗[R] A)_0`, spanned by pure tensors
   `x ⊗ₜ y` with `x * y = 0` and `y * x = 0`) and `PaperLib.Algebra.zeroLieTensorSubmodule`
   (`(A ⊗[R] A)_Lie`, spanned by pure tensors `x ⊗ₜ y` with `x * y - y * x = 0`), together with
   kernel criteria for `TensorProduct.lift` and `AlgEquiv` invariance.
2. **Universal vector-valued and tensor characterizations**: the vector-valued commutator
   factorization `PaperLib.Algebra.IsTwoSidedZeroProductDetermined.exists_linearMap_commutator`,
   the commuting-pair tensor relation
   `PaperLib.Algebra.IsTwoSidedZeroProductDetermined.tmul_sub_mul_tmul_one_mem` (and its
   specialization `PaperLib.Algebra.IsTwoSidedZeroProductDetermined.one_tmul_sub_tmul_one_mem`),
   the converse from zLpd and this tensor relation
   `PaperLib.Algebra.isTwoSidedZeroProductDetermined_of_isZeroLieProductDetermined_and_tmul_mem`,
   the three-way `List.TFAE` equivalence
   `PaperLib.Algebra.tfae_isTwoSidedZeroProductDetermined` and its equivalence corollary
   `PaperLib.Algebra.isTwoSidedZeroProductDetermined_iff_isZeroLieProductDetermined_and_tmul_mem`,
   and the finite-sum tensor characterization of zLpd algebras
   `PaperLib.Algebra.IsZeroLieProductDetermined.sum_finset_tmul_mem_zeroLieTensorSubmodule` and
   `PaperLib.Algebra.isZeroLieProductDetermined_iff_sum_fin_tmul_mem_zeroLieTensorSubmodule`.

## Main definitions

* `PaperLib.Algebra.zeroProductTensorSubmodule`: `R`-submodule of `A ⊗[R] A` spanned by
  two-sided zero-product pure tensors `x ⊗ₜ[R] y` (`x * y = 0` and `y * x = 0`).
* `PaperLib.Algebra.zeroLieTensorSubmodule`: `R`-submodule of `A ⊗[R] A` spanned by commuting
  pure tensors `x ⊗ₜ[R] y` (`x * y - y * x = 0`).

## Main results

* `PaperLib.Algebra.zeroProductTensorSubmodule_def`,
  `PaperLib.Algebra.tmul_mem_zeroProductTensorSubmodule`,
  `PaperLib.Algebra.zeroProductTensorSubmodule_le_ker_lift`,
  `PaperLib.AlgEquiv.map_zeroProductTensorSubmodule`,
  `PaperLib.AlgEquiv.mem_zeroProductTensorSubmodule_iff`: basic API, kernel criterion, and
  isomorphism invariance for `PaperLib.Algebra.zeroProductTensorSubmodule`.
* `PaperLib.Algebra.zeroLieTensorSubmodule_def`,
  `PaperLib.Algebra.tmul_mem_zeroLieTensorSubmodule`,
  `PaperLib.Algebra.zeroLieTensorSubmodule_le_ker_lift`,
  `PaperLib.AlgEquiv.map_zeroLieTensorSubmodule`,
  `PaperLib.AlgEquiv.mem_zeroLieTensorSubmodule_iff`: basic API, kernel criterion, and isomorphism
  invariance for `PaperLib.Algebra.zeroLieTensorSubmodule`.
* `PaperLib.Algebra.IsTwoSidedZeroProductDetermined.exists_linearMap_commutator`: universal
  vector-valued factorization through `TauCeti.commutatorSubmodule` for 2-zpd algebras over a
  field.
* `PaperLib.Algebra.IsTwoSidedZeroProductDetermined.tmul_sub_mul_tmul_one_mem`,
  `PaperLib.Algebra.IsTwoSidedZeroProductDetermined.one_tmul_sub_tmul_one_mem`: tensor-submodule
  relation `z ⊗ₜ[F] w - (z * w) ⊗ₜ[F] 1 ∈ PaperLib.Algebra.zeroProductTensorSubmodule F A` for
  commuting pairs.
* `PaperLib.Algebra.isTwoSidedZeroProductDetermined_of_isZeroLieProductDetermined_and_tmul_mem`,
  `PaperLib.Algebra.tfae_isTwoSidedZeroProductDetermined`,
  `PaperLib.Algebra.isTwoSidedZeroProductDetermined_iff_isZeroLieProductDetermined_and_tmul_mem`:
  three-way characterization of 2-zpd algebras over a field.
* `PaperLib.Algebra.IsZeroLieProductDetermined.sum_finset_tmul_mem_zeroLieTensorSubmodule`,
  `PaperLib.Algebra.isZeroLieProductDetermined_iff_sum_fin_tmul_mem_zeroLieTensorSubmodule`:
  tensor characterization of zLpd algebras over a field.

## References

* Matej Brešar, *Zero Product Determined Algebras*, Frontiers in Mathematics, Springer, 2021,
  DOI: 10.1007/978-3-030-80242-4.
-/

public section

open scoped TensorProduct

namespace PaperLib

/-! ### 1. Zero-product and Lie-commuting tensor submodules -/

section TensorSubmodules

private theorem tensorMap_algEquiv_injective {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    Function.Injective (_root_.TensorProduct.map e.toLinearMap e.toLinearMap) := by
  refine Function.LeftInverse.injective
    (g := _root_.TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap) fun t ↦ ?_
  rw [_root_.TensorProduct.map_map]
  have hcomp : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
    ext x
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply,
      LinearMap.id_apply]
  rw [hcomp, _root_.TensorProduct.map_id, LinearMap.id_apply]

namespace Algebra

/-- The `R`-submodule of `A ⊗[R] A` spanned by pure tensors `x ⊗ₜ[R] y` with
`x * y = 0` and `y * x = 0`. -/
def zeroProductTensorSubmodule (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    Submodule R (A ⊗[R] A) :=
  Submodule.span R {t : A ⊗[R] A | ∃ x y : A, x * y = 0 ∧ y * x = 0 ∧ t = x ⊗ₜ[R] y}

/-- Definitional unfolding of `PaperLib.Algebra.zeroProductTensorSubmodule`. -/
theorem zeroProductTensorSubmodule_def (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    zeroProductTensorSubmodule R A =
      Submodule.span R {t : A ⊗[R] A | ∃ x y : A, x * y = 0 ∧ y * x = 0 ∧ t = x ⊗ₜ[R] y} := by
  rfl

/-- Every pure tensor `x ⊗ₜ[R] y` with `x * y = 0` and `y * x = 0` lies in
`PaperLib.Algebra.zeroProductTensorSubmodule R A`. -/
theorem tmul_mem_zeroProductTensorSubmodule {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {x y : A} (hxy : x * y = 0) (hyx : y * x = 0) :
    x ⊗ₜ[R] y ∈ zeroProductTensorSubmodule R A :=
  Submodule.subset_span ⟨x, y, hxy, hyx, rfl⟩

/-- Any `R`-bilinear map `Φ : A →ₗ[R] A →ₗ[R] M` vanishing on two-sided zero products lifts to a
linear map whose kernel contains `PaperLib.Algebra.zeroProductTensorSubmodule R A`. -/
theorem zeroProductTensorSubmodule_le_ker_lift {R A M : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [AddCommMonoid M] [Module R M] (Φ : A →ₗ[R] A →ₗ[R] M)
    (hΦ : ∀ x y : A, x * y = 0 → y * x = 0 → Φ x y = 0) :
    zeroProductTensorSubmodule R A ≤ LinearMap.ker (_root_.TensorProduct.lift Φ) := by
  rw [zeroProductTensorSubmodule_def, Submodule.span_le]
  rintro t ⟨x, y, hxy, hyx, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, _root_.TensorProduct.lift.tmul, hΦ x y hxy hyx]

end Algebra

namespace AlgEquiv

/-- An `R`-algebra isomorphism `e : A ≃ₐ[R] B` maps
`PaperLib.Algebra.zeroProductTensorSubmodule R A` onto
`PaperLib.Algebra.zeroProductTensorSubmodule R B`. -/
@[simp]
theorem map_zeroProductTensorSubmodule {R A B : Type*} [CommSemiring R] [Semiring A]
    [Semiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    (Algebra.zeroProductTensorSubmodule R A).map
        (_root_.TensorProduct.map e.toLinearMap e.toLinearMap) =
      Algebra.zeroProductTensorSubmodule R B := by
  rw [Algebra.zeroProductTensorSubmodule_def, Algebra.zeroProductTensorSubmodule_def,
    Submodule.map_span]
  have himage :
      _root_.TensorProduct.map e.toLinearMap e.toLinearMap ''
          {t : A ⊗[R] A | ∃ x y : A, x * y = 0 ∧ y * x = 0 ∧ t = x ⊗ₜ[R] y} =
        {t : B ⊗[R] B | ∃ x y : B, x * y = 0 ∧ y * x = 0 ∧ t = x ⊗ₜ[R] y} := by
    ext u
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ⟨x, y, hxy, hyx, rfl⟩, rfl⟩
      refine ⟨e x, e y, ?_, ?_, rfl⟩
      · rw [← map_mul, hxy, map_zero]
      · rw [← map_mul, hyx, map_zero]
    · rintro ⟨x, y, hxy, hyx, rfl⟩
      refine ⟨e.symm x ⊗ₜ[R] e.symm y, ⟨e.symm x, e.symm y, ?_, ?_, rfl⟩, ?_⟩
      · rw [← map_mul, hxy, map_zero]
      · rw [← map_mul, hyx, map_zero]
      · rw [_root_.TensorProduct.map_tmul]
        simp only [_root_.AlgEquiv.toLinearMap_apply, _root_.AlgEquiv.apply_symm_apply]
  rw [himage]

/-- Membership in `PaperLib.Algebra.zeroProductTensorSubmodule` is preserved and reflected by an
`R`-algebra isomorphism `e : A ≃ₐ[R] B`. -/
@[simp, grind =]
theorem mem_zeroProductTensorSubmodule_iff {R A B : Type*} [CommSemiring R]
    [Semiring A] [Semiring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {t : A ⊗[R] A} :
    _root_.TensorProduct.map e.toLinearMap e.toLinearMap t ∈
        Algebra.zeroProductTensorSubmodule R B ↔
      t ∈ Algebra.zeroProductTensorSubmodule R A := by
  rw [← map_zeroProductTensorSubmodule e]
  exact ⟨fun ⟨u, hu, hut⟩ ↦ (tensorMap_algEquiv_injective e hut) ▸ hu, fun ht ↦ ⟨t, ht, rfl⟩⟩

end AlgEquiv

namespace Algebra

/-- The `R`-submodule of `A ⊗[R] A` spanned by pure tensors `x ⊗ₜ[R] y` with
`x * y - y * x = 0`. -/
def zeroLieTensorSubmodule (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    Submodule R (A ⊗[R] A) :=
  Submodule.span R {t : A ⊗[R] A | ∃ x y : A, x * y - y * x = 0 ∧ t = x ⊗ₜ[R] y}

/-- Definitional unfolding of `PaperLib.Algebra.zeroLieTensorSubmodule`. -/
theorem zeroLieTensorSubmodule_def (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    zeroLieTensorSubmodule R A =
      Submodule.span R {t : A ⊗[R] A | ∃ x y : A, x * y - y * x = 0 ∧ t = x ⊗ₜ[R] y} := by
  rfl

/-- Every pure tensor `x ⊗ₜ[R] y` with `x * y - y * x = 0` lies in
`PaperLib.Algebra.zeroLieTensorSubmodule R A`. -/
theorem tmul_mem_zeroLieTensorSubmodule {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {x y : A} (hxy : x * y - y * x = 0) :
    x ⊗ₜ[R] y ∈ zeroLieTensorSubmodule R A :=
  Submodule.subset_span ⟨x, y, hxy, rfl⟩

/-- Any `R`-bilinear map `Φ : A →ₗ[R] A →ₗ[R] M` vanishing on commuting pairs lifts to a linear
map whose kernel contains `PaperLib.Algebra.zeroLieTensorSubmodule R A`. -/
theorem zeroLieTensorSubmodule_le_ker_lift {R A M : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] (Φ : A →ₗ[R] A →ₗ[R] M)
    (hΦ : ∀ x y : A, x * y - y * x = 0 → Φ x y = 0) :
    zeroLieTensorSubmodule R A ≤ LinearMap.ker (_root_.TensorProduct.lift Φ) := by
  rw [zeroLieTensorSubmodule_def, Submodule.span_le]
  rintro t ⟨x, y, hxy, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, _root_.TensorProduct.lift.tmul, hΦ x y hxy]

end Algebra

namespace AlgEquiv

/-- An `R`-algebra isomorphism `e : A ≃ₐ[R] B` maps `PaperLib.Algebra.zeroLieTensorSubmodule R A`
onto `PaperLib.Algebra.zeroLieTensorSubmodule R B`. -/
@[simp]
theorem map_zeroLieTensorSubmodule {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    (Algebra.zeroLieTensorSubmodule R A).map
        (_root_.TensorProduct.map e.toLinearMap e.toLinearMap) =
      Algebra.zeroLieTensorSubmodule R B := by
  rw [Algebra.zeroLieTensorSubmodule_def, Algebra.zeroLieTensorSubmodule_def, Submodule.map_span]
  have himage :
      _root_.TensorProduct.map e.toLinearMap e.toLinearMap ''
          {t : A ⊗[R] A | ∃ x y : A, x * y - y * x = 0 ∧ t = x ⊗ₜ[R] y} =
        {t : B ⊗[R] B | ∃ x y : B, x * y - y * x = 0 ∧ t = x ⊗ₜ[R] y} := by
    ext u
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ⟨x, y, hxy, rfl⟩, rfl⟩
      refine ⟨e x, e y, ?_, rfl⟩
      rw [← map_mul, ← map_mul, ← map_sub, hxy, map_zero]
    · rintro ⟨x, y, hxy, rfl⟩
      refine ⟨e.symm x ⊗ₜ[R] e.symm y, ⟨e.symm x, e.symm y, ?_, rfl⟩, ?_⟩
      · rw [← map_mul, ← map_mul, ← map_sub, hxy, map_zero]
      · rw [_root_.TensorProduct.map_tmul]
        simp only [_root_.AlgEquiv.toLinearMap_apply, _root_.AlgEquiv.apply_symm_apply]
  rw [himage]

/-- Membership in `PaperLib.Algebra.zeroLieTensorSubmodule` is preserved and reflected by an
`R`-algebra isomorphism `e : A ≃ₐ[R] B`. -/
@[simp, grind =]
theorem mem_zeroLieTensorSubmodule_iff {R A B : Type*} [CommRing R] [Ring A]
    [Ring B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) {t : A ⊗[R] A} :
    _root_.TensorProduct.map e.toLinearMap e.toLinearMap t ∈ Algebra.zeroLieTensorSubmodule R B ↔
      t ∈ Algebra.zeroLieTensorSubmodule R A := by
  rw [← map_zeroLieTensorSubmodule e]
  exact ⟨fun ⟨u, hu, hut⟩ ↦ (tensorMap_algEquiv_injective e hut) ▸ hu, fun ht ↦ ⟨t, ht, rfl⟩⟩

end AlgEquiv

end TensorSubmodules

namespace Algebra

/-! ### 2. Universal vector-valued and tensor characterizations -/

section TensorEquivalence

private def subMulOneBilin {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommGroup M] [Module R M] (Φ : A →ₗ[R] A →ₗ[R] M) : A →ₗ[R] A →ₗ[R] M :=
  LinearMap.mk₂ R (fun x y ↦ Φ x y - Φ (x * y) 1)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, add_mul]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, mul_add]; abel)
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, smul_sub])

private def commutatorTensorMap (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    A ⊗[R] A →ₗ[R] TauCeti.commutatorSubmodule R A :=
  _root_.TensorProduct.lift <|
    LinearMap.mk₂ R
      (fun x y : A ↦
        (⟨x * y - y * x, TauCeti.mul_sub_mul_mem_commutatorSubmodule R A x y⟩ :
          TauCeti.commutatorSubmodule R A))
      (fun x₁ x₂ y ↦ Subtype.ext (by simp only [Submodule.coe_add, add_mul, mul_add]; abel))
      (fun r x y ↦ Subtype.ext (by
        simp only [SetLike.val_smul, smul_mul_assoc, mul_smul_comm, smul_sub]))
      (fun x y₁ y₂ ↦ Subtype.ext (by simp only [Submodule.coe_add, mul_add, add_mul]; abel))
      (fun r x y ↦ Subtype.ext (by
        simp only [SetLike.val_smul, mul_smul_comm, smul_mul_assoc, smul_sub]))

private theorem commutatorTensorMap_tmul {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (x y : A) :
    commutatorTensorMap R A (x ⊗ₜ[R] y) =
      ⟨x * y - y * x, TauCeti.mul_sub_mul_mem_commutatorSubmodule R A x y⟩ :=
  rfl

private theorem commutatorTensorMap_surjective (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    Function.Surjective (commutatorTensorMap R A) := by
  let S' : Submodule R A :=
    (LinearMap.range (commutatorTensorMap R A)).map (TauCeti.commutatorSubmodule R A).subtype
  have hle : TauCeti.commutatorSubmodule R A ≤ S' := by
    rw [← Submodule.ker_mkQ S', TauCeti.commutatorSubmodule_le_ker_iff]
    intro x y
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨commutatorTensorMap R A (x ⊗ₜ[R] y), ⟨x ⊗ₜ[R] y, rfl⟩, rfl⟩
  intro z
  have hz : (z : A) ∈ S' := hle z.2
  rcases hz with ⟨w, hw, hwz⟩
  rcases hw with ⟨t, rfl⟩
  exact ⟨t, Subtype.ext hwz⟩

private noncomputable def factorThroughCommutator {R A M : Type*} [CommRing R] [Ring A]
    [Algebra R A] [AddCommGroup M] [Module R M] (Ψ : A ⊗[R] A →ₗ[R] M)
    (hker : LinearMap.ker (commutatorTensorMap R A) ≤ LinearMap.ker Ψ) :
    TauCeti.commutatorSubmodule R A →ₗ[R] M :=
  ((LinearMap.ker (commutatorTensorMap R A)).liftQ Ψ hker).comp
    ((commutatorTensorMap R A).quotKerEquivOfSurjective
      (commutatorTensorMap_surjective R A)).symm.toLinearMap

private theorem factorThroughCommutator_tmul {R A M : Type*} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup M] [Module R M] (Ψ : A ⊗[R] A →ₗ[R] M)
    (hker : LinearMap.ker (commutatorTensorMap R A) ≤ LinearMap.ker Ψ) (x y : A) :
    factorThroughCommutator Ψ hker
        ⟨x * y - y * x, TauCeti.mul_sub_mul_mem_commutatorSubmodule R A x y⟩ =
      Ψ (x ⊗ₜ[R] y) := by
  have hsymm :
      ((commutatorTensorMap R A).quotKerEquivOfSurjective
        (commutatorTensorMap_surjective R A)).symm (commutatorTensorMap R A (x ⊗ₜ[R] y)) =
        Submodule.Quotient.mk (x ⊗ₜ[R] y) :=
    LinearMap.quotKerEquivOfSurjective_symm_apply (commutatorTensorMap R A)
      (commutatorTensorMap_surjective R A) (x ⊗ₜ[R] y)
  calc
    factorThroughCommutator Ψ hker
          ⟨x * y - y * x, TauCeti.mul_sub_mul_mem_commutatorSubmodule R A x y⟩
      = factorThroughCommutator Ψ hker (commutatorTensorMap R A (x ⊗ₜ[R] y)) := rfl
    _ = ((LinearMap.ker (commutatorTensorMap R A)).liftQ Ψ hker)
          (Submodule.Quotient.mk (x ⊗ₜ[R] y)) := by
        simp only [factorThroughCommutator, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm]
    _ = Ψ (x ⊗ₜ[R] y) := rfl

private theorem exists_extend_from_submodule {F A M : Type*} [Field F] [AddCommGroup A]
    [Module F A] [AddCommGroup M] [Module F M] (S : Submodule F A) (T : S →ₗ[F] M) :
    ∃ τ : A →ₗ[F] M, ∀ z : S, τ z = T z := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl S
  have hq' : IsCompl (LinearMap.range S.subtype) q := by
    simpa only [Submodule.range_subtype] using hq
  let proj : A →ₗ[F] S := LinearMap.linearProjOfIsCompl q S.subtype Subtype.val_injective hq'
  refine ⟨T.comp proj, fun z ↦ ?_⟩
  rw [LinearMap.comp_apply]
  exact congrArg T
    (LinearMap.linearProjOfIsCompl_apply_left q S.subtype Subtype.val_injective hq' z)

/-- Universal vector-valued characterization of 2-zpd algebras over a field: every `F`-bilinear
map `Φ : A →ₗ[F] A →ₗ[F] X` vanishing on two-sided zero products satisfies
`Φ x y - Φ (x * y) 1 = T ⟨x * y - y * x, _⟩` for some `F`-linear map
`T : TauCeti.commutatorSubmodule F A →ₗ[F] X`. -/
theorem IsTwoSidedZeroProductDetermined.exists_linearMap_commutator.{u, v, w} {F : Type u}
    {A : Type v} {X : Type w} [Field F] [Ring A] [Algebra F A]
    [IsTwoSidedZeroProductDetermined F A] [AddCommGroup X] [Module F X] (Φ : A →ₗ[F] A →ₗ[F] X)
    (hΦ : ∀ x y : A, x * y = 0 → y * x = 0 → Φ x y = 0) :
    ∃ T : TauCeti.commutatorSubmodule F A →ₗ[F] X,
      ∀ x y : A, Φ x y - Φ (x * y) 1 =
        T ⟨x * y - y * x, TauCeti.mul_sub_mul_mem_commutatorSubmodule F A x y⟩ := by
  let Ψ : A ⊗[F] A →ₗ[F] X := _root_.TensorProduct.lift (subMulOneBilin Φ)
  have hker : LinearMap.ker (commutatorTensorMap F A) ≤ LinearMap.ker Ψ := by
    intro t ht
    rw [LinearMap.mem_ker] at ht ⊢
    by_contra hΨt
    obtain ⟨ω, hωt, _⟩ := Submodule.exists_le_ker_of_notMem ((Submodule.mem_bot F).not.mpr hΨt)
    let φ : LinearMap.BilinForm F A := Φ.compr₂ ω
    have hφ : ∀ x y : A, x * y = 0 → y * x = 0 → φ x y = 0 := by
      intro x y hxy hyx
      simp only [φ, LinearMap.compr₂_apply, hΦ x y hxy hyx, map_zero]
    obtain ⟨τ, hτ⟩ := isTwoSidedZeroProductDetermined_iff_sub_one_eq_lie.mp inferInstance φ hφ
    have hcomp : ω.comp Ψ =
        (τ.comp (TauCeti.commutatorSubmodule F A).subtype).comp (commutatorTensorMap F A) := by
      refine _root_.TensorProduct.ext' fun x y ↦ ?_
      simp only [LinearMap.comp_apply, Ψ, _root_.TensorProduct.lift.tmul, subMulOneBilin,
        LinearMap.mk₂_apply, commutatorTensorMap_tmul, Submodule.coe_subtype]
      rw [map_sub]
      exact hτ x y
    have hzero : ω (Ψ t) = 0 := by
      have heval := DFunLike.congr_fun hcomp t
      simp only [LinearMap.comp_apply, ht, map_zero] at heval
      exact heval
    exact hωt hzero
  refine ⟨factorThroughCommutator Ψ hker, fun x y ↦ ?_⟩
  exact (factorThroughCommutator_tmul Ψ hker x y).symm

/-- Over a field `F`, in any 2-zpd `F`-algebra `A`, every commuting pair `z, w : A` satisfies
`z ⊗ₜ[F] w - (z * w) ⊗ₜ[F] (1 : A) ∈ PaperLib.Algebra.zeroProductTensorSubmodule F A`. -/
theorem IsTwoSidedZeroProductDetermined.tmul_sub_mul_tmul_one_mem {F A : Type*} [Field F] [Ring A]
    [Algebra F A] [IsTwoSidedZeroProductDetermined F A] {z w : A} (hzw : z * w - w * z = 0) :
    z ⊗ₜ[F] w - (z * w) ⊗ₜ[F] (1 : A) ∈ zeroProductTensorSubmodule F A := by
  let S := zeroProductTensorSubmodule F A
  let q : A ⊗[F] A →ₗ[F] (A ⊗[F] A) ⧸ S := S.mkQ
  let Φ : A →ₗ[F] A →ₗ[F] (A ⊗[F] A) ⧸ S := (_root_.TensorProduct.mk F A A).compr₂ q
  have hΦ : ∀ x y : A, x * y = 0 → y * x = 0 → Φ x y = 0 := by
    intro x y hxy hyx
    simp only [Φ, LinearMap.compr₂_apply, _root_.TensorProduct.mk_apply, q,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact tmul_mem_zeroProductTensorSubmodule hxy hyx
  obtain ⟨T, hT⟩ := IsTwoSidedZeroProductDetermined.exists_linearMap_commutator Φ hΦ
  have hzero : (⟨z * w - w * z, TauCeti.mul_sub_mul_mem_commutatorSubmodule F A z w⟩ :
      TauCeti.commutatorSubmodule F A) = 0 := Subtype.ext hzw
  have hq : q (z ⊗ₜ[F] w - (z * w) ⊗ₜ[F] (1 : A)) = 0 := by
    have hzwT := hT z w
    rw [hzero, map_zero] at hzwT
    simpa only [Φ, LinearMap.compr₂_apply, _root_.TensorProduct.mk_apply, ← map_sub] using hzwT
  rw [← Submodule.ker_mkQ (zeroProductTensorSubmodule F A)]
  exact hq

/-- Over a field `F`, in any 2-zpd `F`-algebra `A`, every element `w : A` satisfies
`(1 : A) ⊗ₜ[F] w - w ⊗ₜ[F] (1 : A) ∈ PaperLib.Algebra.zeroProductTensorSubmodule F A`. -/
theorem IsTwoSidedZeroProductDetermined.one_tmul_sub_tmul_one_mem {F A : Type*} [Field F] [Ring A]
    [Algebra F A] [IsTwoSidedZeroProductDetermined F A] (w : A) :
    (1 : A) ⊗ₜ[F] w - w ⊗ₜ[F] (1 : A) ∈ zeroProductTensorSubmodule F A := by
  have h := IsTwoSidedZeroProductDetermined.tmul_sub_mul_tmul_one_mem (F := F) (z := (1 : A))
    (w := w) (by rw [one_mul, mul_one, sub_self])
  simpa only [one_mul] using h

/-- Over any commutative ring `R`, if `A` is zLpd and satisfies
`z ⊗ₜ[R] w - (z * w) ⊗ₜ[R] 1 ∈ PaperLib.Algebra.zeroProductTensorSubmodule R A` whenever
`z * w - w * z = 0`, then `A` is 2-zpd over `R`. -/
theorem isTwoSidedZeroProductDetermined_of_isZeroLieProductDetermined_and_tmul_mem {R A : Type*}
    [CommRing R] [Ring A] [Algebra R A] [IsZeroLieProductDetermined R A]
    (h : ∀ z w : A, z * w - w * z = 0 →
      z ⊗ₜ[R] w - (z * w) ⊗ₜ[R] (1 : A) ∈ zeroProductTensorSubmodule R A) :
    IsTwoSidedZeroProductDetermined R A := by
  rw [isTwoSidedZeroProductDetermined_iff_sub_one_eq_lie]
  intro φ hφ
  let ψ : LinearMap.BilinForm R A := subMulOneBilin φ
  have hle := zeroProductTensorSubmodule_le_ker_lift φ hφ
  have hψ : ∀ z w : A, z * w - w * z = 0 → ψ z w = 0 := by
    intro z w hzw
    have hmem := h z w hzw
    have hker := LinearMap.mem_ker.mp (hle hmem)
    simpa only [ψ, subMulOneBilin, LinearMap.mk₂_apply, map_sub,
      _root_.TensorProduct.lift.tmul] using hker
  obtain ⟨τ, hτ⟩ := IsZeroLieProductDetermined.exists_linearMap_lie ψ hψ
  exact ⟨τ, fun x y ↦ hτ x y⟩

/-- Three-way characterization of two-sided zero product determined algebras over a field `F`:
1. `A` is 2-zpd over `F`;
2. every `F`-bilinear map `Φ : A →ₗ[F] A →ₗ[F] X` (for `X : Type (max u v)`) vanishing on
   two-sided zero products factors via `Φ x y - Φ (x * y) 1 = T (x * y - y * x)` for some
   `T : TauCeti.commutatorSubmodule F A →ₗ[F] X`;
3. `A` is zLpd over `F` and
   `z ⊗ₜ[F] w - (z * w) ⊗ₜ[F] 1 ∈ PaperLib.Algebra.zeroProductTensorSubmodule F A` whenever
   `z * w - w * z = 0`. -/
theorem tfae_isTwoSidedZeroProductDetermined.{u, v} {F : Type u} {A : Type v} [Field F] [Ring A]
    [Algebra F A] :
    List.TFAE
      [IsTwoSidedZeroProductDetermined F A,
        ∀ (X : Type (max u v)) [AddCommGroup X] [Module F X] (Φ : A →ₗ[F] A →ₗ[F] X),
          (∀ x y : A, x * y = 0 → y * x = 0 → Φ x y = 0) →
            ∃ T : TauCeti.commutatorSubmodule F A →ₗ[F] X,
              ∀ x y : A, Φ x y - Φ (x * y) 1 =
                T ⟨x * y - y * x, TauCeti.mul_sub_mul_mem_commutatorSubmodule F A x y⟩,
        IsZeroLieProductDetermined F A ∧
          ∀ z w : A, z * w - w * z = 0 →
            z ⊗ₜ[F] w - (z * w) ⊗ₜ[F] (1 : A) ∈ zeroProductTensorSubmodule F A] := by
  tfae_have 1 → 2 := fun _ X _ _ Φ hΦ ↦
    IsTwoSidedZeroProductDetermined.exists_linearMap_commutator Φ hΦ
  tfae_have 2 → 1 := by
    intro h
    rw [isTwoSidedZeroProductDetermined_iff_sub_one_eq_lie]
    intro φ hφ
    let e : ULift.{v} F ≃ₗ[F] F := ULift.moduleEquiv
    let Φ : A →ₗ[F] A →ₗ[F] ULift.{v} F := φ.compr₂ e.symm.toLinearMap
    have hΦ : ∀ x y : A, x * y = 0 → y * x = 0 → Φ x y = 0 := by
      intro x y hxy hyx
      simp only [Φ, LinearMap.compr₂_apply, hφ x y hxy hyx, map_zero]
    obtain ⟨T, hT⟩ := h (ULift.{v} F) Φ hΦ
    let T₀ : TauCeti.commutatorSubmodule F A →ₗ[F] F := e.toLinearMap.comp T
    obtain ⟨τ, hτ⟩ := exists_extend_from_submodule (TauCeti.commutatorSubmodule F A) T₀
    refine ⟨τ, fun x y ↦ ?_⟩
    have hxy := congrArg e (hT x y)
    simp only [Φ, map_sub, LinearMap.compr₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at hxy
    rw [hxy]
    exact (hτ ⟨x * y - y * x, TauCeti.mul_sub_mul_mem_commutatorSubmodule F A x y⟩).symm
  tfae_have 1 → 3 := fun _ ↦
    ⟨IsTwoSidedZeroProductDetermined.isZeroLieProductDetermined,
      fun _ _ hzw ↦ IsTwoSidedZeroProductDetermined.tmul_sub_mul_tmul_one_mem hzw⟩
  tfae_have 3 → 1 := fun ⟨_, h⟩ ↦
    isTwoSidedZeroProductDetermined_of_isZeroLieProductDetermined_and_tmul_mem h
  tfae_finish

/-- Over a field `F`, an `F`-algebra `A` is 2-zpd if and only if it is zLpd and satisfies
`z ⊗ₜ[F] w - (z * w) ⊗ₜ[F] 1 ∈ PaperLib.Algebra.zeroProductTensorSubmodule F A` whenever
`z * w - w * z = 0`. -/
theorem isTwoSidedZeroProductDetermined_iff_isZeroLieProductDetermined_and_tmul_mem
    {F A : Type*} [Field F] [Ring A] [Algebra F A] :
    IsTwoSidedZeroProductDetermined F A ↔
      IsZeroLieProductDetermined F A ∧
        ∀ z w : A, z * w - w * z = 0 →
          z ⊗ₜ[F] w - (z * w) ⊗ₜ[F] (1 : A) ∈ zeroProductTensorSubmodule F A :=
  tfae_isTwoSidedZeroProductDetermined.out 1 3

/-- Over a field `F`, in any zLpd `F`-algebra `A`, if `∑ i ∈ s, (z i * w i - w i * z i) = 0`,
then `∑ i ∈ s, z i ⊗ₜ[F] w i ∈ PaperLib.Algebra.zeroLieTensorSubmodule F A`. -/
theorem IsZeroLieProductDetermined.sum_finset_tmul_mem_zeroLieTensorSubmodule {F A ι : Type*}
    [Field F] [Ring A] [Algebra F A] [IsZeroLieProductDetermined F A] (s : Finset ι)
    (z w : ι → A) (hsum : (∑ i ∈ s, (z i * w i - w i * z i)) = 0) :
    (∑ i ∈ s, z i ⊗ₜ[F] w i) ∈ zeroLieTensorSubmodule F A := by
  by_contra hnot
  obtain ⟨ω, hωt, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  let φ : LinearMap.BilinForm F A := (_root_.TensorProduct.mk F A A).compr₂ ω
  have hφ : ∀ x y : A, x * y - y * x = 0 → φ x y = 0 := by
    intro x y hxy
    exact LinearMap.mem_ker.mp (hker (tmul_mem_zeroLieTensorSubmodule hxy))
  obtain ⟨τ, hτ⟩ := IsZeroLieProductDetermined.exists_linearMap_lie φ hφ
  have hzero : ω (∑ i ∈ s, z i ⊗ₜ[F] w i) = 0 := by
    calc
      ω (∑ i ∈ s, z i ⊗ₜ[F] w i) = ∑ i ∈ s, ω (z i ⊗ₜ[F] w i) := map_sum ω _ s
      _ = ∑ i ∈ s, φ (z i) (w i) := rfl
      _ = ∑ i ∈ s, τ (z i * w i - w i * z i) := by
          refine Finset.sum_congr rfl fun i _ ↦ hτ (z i) (w i)
      _ = τ (∑ i ∈ s, (z i * w i - w i * z i)) := (map_sum τ _ s).symm
      _ = τ 0 := by rw [hsum]
      _ = 0 := map_zero τ
  exact hωt hzero

/-- Over a field `F`, an `F`-algebra `A` is zLpd if and only if for every finite tuple of pairs
`(z i, w i)` (`i : Fin n`) with `∑ i, (z i * w i - w i * z i) = 0`, we have
`∑ i, z i ⊗ₜ[F] w i ∈ PaperLib.Algebra.zeroLieTensorSubmodule F A`. -/
theorem isZeroLieProductDetermined_iff_sum_fin_tmul_mem_zeroLieTensorSubmodule {F A : Type*}
    [Field F] [Ring A] [Algebra F A] :
    IsZeroLieProductDetermined F A ↔
      ∀ (n : ℕ) (z w : Fin n → A),
        (∑ i : Fin n, (z i * w i - w i * z i)) = 0 →
          (∑ i : Fin n, z i ⊗ₜ[F] w i) ∈ zeroLieTensorSubmodule F A := by
  constructor
  · intro _ n z w hsum
    exact IsZeroLieProductDetermined.sum_finset_tmul_mem_zeroLieTensorSubmodule Finset.univ z w hsum
  · intro h
    rw [isZeroLieProductDetermined_iff]
    intro φ hφ
    have hker : LinearMap.ker (commutatorTensorMap F A) ≤
        LinearMap.ker (_root_.TensorProduct.lift φ) := by
      intro t ht
      rw [LinearMap.mem_ker] at ht
      obtain ⟨n, z, w, rfl⟩ := _root_.TensorProduct.exists_sum_tmul_eq t
      have hsum : (∑ i : Fin n, (z i * w i - w i * z i)) = 0 := by
        have hval : ((commutatorTensorMap F A (∑ i : Fin n, z i ⊗ₜ[F] w i) :
            TauCeti.commutatorSubmodule F A) : A) = 0 := congrArg Subtype.val ht
        simpa only [map_sum, commutatorTensorMap_tmul, Submodule.coe_sum] using hval
      exact zeroLieTensorSubmodule_le_ker_lift φ hφ (h n z w hsum)
    obtain ⟨τ, hτ⟩ := exists_extend_from_submodule (TauCeti.commutatorSubmodule F A)
      (factorThroughCommutator (_root_.TensorProduct.lift φ) hker)
    refine ⟨τ, fun x y ↦ ?_⟩
    calc
      φ x y = _root_.TensorProduct.lift φ (x ⊗ₜ[F] y) := rfl
      _ = factorThroughCommutator (_root_.TensorProduct.lift φ) hker
            ⟨x * y - y * x, TauCeti.mul_sub_mul_mem_commutatorSubmodule F A x y⟩ :=
          (factorThroughCommutator_tmul (_root_.TensorProduct.lift φ) hker x y).symm
      _ = τ (x * y - y * x) :=
          (hτ ⟨x * y - y * x, TauCeti.mul_sub_mul_mem_commutatorSubmodule F A x y⟩).symm

end TensorEquivalence

end Algebra

end PaperLib
