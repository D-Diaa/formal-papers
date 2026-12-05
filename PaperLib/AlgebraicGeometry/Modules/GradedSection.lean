module

public import Mathlib.Algebra.DirectSum.Algebra

/-!
# Graded Section Module Actions, Irrelevant Saturation, and Normal Section Rings

Over a commutative ring `k` and an `ℕ`-indexed family `H : ℕ → Type*` of `k`-modules, this module
develops the algebraic backbone of `ℤ`-graded section module families `M : ℤ → Type*` (Stacks
Project, Tags 01PZ and 0B8F):

1. **Graded section actions, homomorphisms, equivalences, and saturation predicates**:
   `DirectSum.GradedSectionAction`, `DirectSum.GradedSectionHom`, `DirectSum.GradedSectionEquiv`,
   `DirectSum.IsHighDegreeTorsionFree`, `DirectSum.IsIrrelevantTorsionFree`,
   `DirectSum.GradedSectionHom.IsIrrelevantClosed`, `DirectSum.GradedSectionHom.IsAsymptoticIso`,
   and `DirectSum.GradedSectionHom.IsSaturatedHom`, proving that saturation promotes asymptotic
   isomorphisms to global graded equivalences uniquely (`IsSaturatedHom.toEquiv`,
   `IsSaturatedHom.existsUnique_equiv`).
2. **Root-closed asymptotically full section subrings**:
   `DirectSum.IsAsymptoticallyFull` and `DirectSum.IsRootClosed`, proving `A n = ⊤` in every degree
   (`DirectSum.eq_top_of_isRootClosed_of_isAsymptoticallyFull`) and the unique homogeneous
   `k`-algebra isomorphism `DirectSum.algEquivOfRootClosedAsymptoticallyFull`.
3. **Shifted evaluation, finite coproducts, truncations, and skyscraper separation witnesses**:
   `DirectSum.IsUnitalGradedSectionAction`, `DirectSum.GradedNatExt`, `DirectSum.GradedShift`,
   `DirectSum.shiftedNatExtHomEquiv`, `DirectSum.GradedSectionHom.directSumLeftEquiv`,
   `DirectSum.shiftedDirectSumNatExtHomEquiv`, `DirectSum.GradedTruncGe`,
   `DirectSum.truncGeInclusion`, `DirectSum.ConstGrade`, `DirectSum.SkyscraperZero`, and
   `DirectSum.not_isIrrelevantTorsionFree_skyscraperZero`.

## Main declarations

* `DirectSum.GradedSectionAction`, `DirectSum.GradedSectionHom`, `DirectSum.GradedSectionEquiv`,
  `DirectSum.IsHighDegreeTorsionFree`, `DirectSum.IsIrrelevantTorsionFree`,
  `DirectSum.GradedSectionHom.IsIrrelevantClosed`, `DirectSum.GradedSectionHom.IsAsymptoticIso`,
  `DirectSum.GradedSectionHom.IsSaturatedHom`, `DirectSum.GradedSectionHom.IsSaturatedHom.toEquiv`,
  `DirectSum.GradedSectionHom.IsSaturatedHom.existsUnique_equiv`
* `DirectSum.IsAsymptoticallyFull`, `DirectSum.IsRootClosed`,
  `DirectSum.eq_top_of_isRootClosed_of_isAsymptoticallyFull`,
  `DirectSum.algEquivOfRootClosedAsymptoticallyFull`
* `DirectSum.IsUnitalGradedSectionAction`, `DirectSum.GradedNatExt`, `DirectSum.GradedShift`,
  `DirectSum.shiftedNatExtHomEquiv`, `DirectSum.shiftedDirectSumNatExtHomEquiv`,
  `DirectSum.GradedTruncGe`, `DirectSum.truncGeInclusion`, `DirectSum.SkyscraperZero`,
  `DirectSum.not_isIrrelevantTorsionFree_skyscraperZero`
-/

public section

open scoped DirectSum

universe u v w

namespace DirectSum
section GradedSectionDefs
variable (k : Type*) [CommRing k] (H : ℕ → Type*) [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]

/-- A **graded section action** of `H : ℕ → Type*` on `M : ℤ → Type*` over `k`. -/
class GradedSectionAction (M : ℤ → Type*) [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)] where
  /-- Degree-`(n, m)` `k`-bilinear action map `H n →ₗ[k] M m →ₗ[k] M ((n : ℤ) + m)`. -/
  hmul (n : ℕ) (m : ℤ) : H n →ₗ[k] M m →ₗ[k] M ((n : ℤ) + m)

/-- Bundled **graded section homomorphism** `Φ : M → F` over `(k, H)`. -/
@[ext] structure GradedSectionHom
    (M : ℤ → Type*) [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)] [GradedSectionAction k H M]
    (F : ℤ → Type*) [∀ m, AddCommGroup (F m)] [∀ m, Module k (F m)]
    [GradedSectionAction k H F] where
  /-- Degree-`m` `k`-linear map `M m →ₗ[k] F m`. -/
  hom : ∀ m : ℤ, M m →ₗ[k] F m
  /-- Equivariance with respect to homogeneous section multiplication. -/
  map_hmul (n : ℕ) (m : ℤ) (s : H n) (x : M m) :
    hom ((n : ℤ) + m) (GradedSectionAction.hmul (k := k) (H := H) n m s x) =
      GradedSectionAction.hmul (k := k) (H := H) n m s (hom m x)

/-- Bundled **graded section equivalence** `E : M ≃ F` over `(k, H)`. -/
@[ext] structure GradedSectionEquiv
    (M : ℤ → Type*) [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)] [GradedSectionAction k H M]
    (F : ℤ → Type*) [∀ m, AddCommGroup (F m)] [∀ m, Module k (F m)]
    [GradedSectionAction k H F] where
  /-- Degree-`m` `k`-linear equivalence `M m ≃ₗ[k] F m`. -/
  equiv : ∀ m : ℤ, M m ≃ₗ[k] F m
  /-- Equivariance with respect to homogeneous section multiplication. -/
  map_hmul (n : ℕ) (m : ℤ) (s : H n) (x : M m) :
    equiv ((n : ℤ) + m) (GradedSectionAction.hmul (k := k) (H := H) n m s x) =
      GradedSectionAction.hmul (k := k) (H := H) n m s (equiv m x)
end GradedSectionDefs

namespace GradedSectionHom
section AlgebraicStructure
variable {k : Type*} [CommRing k] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
  {M M₁ M₂ M₃ F : ℤ → Type*}
  [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)] [GradedSectionAction k H M]
  [∀ m, AddCommGroup (M₁ m)] [∀ m, Module k (M₁ m)] [GradedSectionAction k H M₁]
  [∀ m, AddCommGroup (M₂ m)] [∀ m, Module k (M₂ m)] [GradedSectionAction k H M₂]
  [∀ m, AddCommGroup (M₃ m)] [∀ m, Module k (M₃ m)] [GradedSectionAction k H M₃]
  [∀ m, AddCommGroup (F m)] [∀ m, Module k (F m)] [GradedSectionAction k H F]

/-- Identity graded section homomorphism on `M`. -/
def id : GradedSectionHom k H M M := ⟨fun _ ↦ LinearMap.id, fun _ _ _ _ ↦ rfl⟩

/-- Definitional unfolding of the identity graded section homomorphism `GradedSectionHom.id`. -/
theorem id_def : (id : GradedSectionHom k H M M) = ⟨fun _ ↦ LinearMap.id, fun _ _ _ _ ↦ rfl⟩ := by
  rfl

/-- Evaluation of the identity graded section homomorphism in degree `m`. -/
@[simp, grind =] theorem id_hom_apply (m : ℤ) (x : M m) :
    (id : GradedSectionHom k H M M).hom m x = x := by rfl

/-- Composition of graded section homomorphisms. -/
def comp (Ψ : GradedSectionHom k H M₂ M₃) (Φ : GradedSectionHom k H M₁ M₂) :
    GradedSectionHom k H M₁ M₃ :=
  ⟨fun m ↦ (Ψ.hom m).comp (Φ.hom m), fun n m s x ↦ by simp [Φ.map_hmul, Ψ.map_hmul]⟩

/-- Degree-wise unfolding of `GradedSectionHom.comp`. -/
theorem comp_def (Ψ : GradedSectionHom k H M₂ M₃) (Φ : GradedSectionHom k H M₁ M₂) :
    (Ψ.comp Φ).hom = fun m ↦ (Ψ.hom m).comp (Φ.hom m) := by rfl

/-- Evaluation of a composite graded section homomorphism in degree `m`. -/
@[simp, grind =] theorem comp_hom_apply (Ψ : GradedSectionHom k H M₂ M₃)
    (Φ : GradedSectionHom k H M₁ M₂) (m : ℤ) (x : M₁ m) :
    (Ψ.comp Φ).hom m x = Ψ.hom m (Φ.hom m x) := by rfl

/-- Left identity law for composition of graded section homomorphisms. -/
@[simp, grind =] theorem id_comp (Φ : GradedSectionHom k H M₁ M₂) :
    (id : GradedSectionHom k H M₂ M₂).comp Φ = Φ := by ext m x; rfl

/-- Right identity law for composition of graded section homomorphisms. -/
@[simp, grind =] theorem comp_id (Φ : GradedSectionHom k H M₁ M₂) :
    Φ.comp (id : GradedSectionHom k H M₁ M₁) = Φ := by ext m x; rfl

/-- Associativity of composition of graded section homomorphisms. -/
theorem comp_assoc (Θ : GradedSectionHom k H M₃ F) (Ψ : GradedSectionHom k H M₂ M₃)
    (Φ : GradedSectionHom k H M₁ M₂) : (Θ.comp Ψ).comp Φ = Θ.comp (Ψ.comp Φ) := by ext m x; rfl

/-- Direct-sum `k`-linear map `(⨁ m, M m) →ₗ[k] (⨁ m, F m)` induced by `Φ`. -/
def directSumMap (Φ : GradedSectionHom k H M F) : (⨁ m : ℤ, M m) →ₗ[k] (⨁ m : ℤ, F m) :=
  DirectSum.lmap Φ.hom

/-- Definitional unfolding of `GradedSectionHom.directSumMap`. -/
theorem directSumMap_def (Φ : GradedSectionHom k H M F) :
    Φ.directSumMap = DirectSum.lmap Φ.hom := by rfl

/-- Degree-`m` component of `Φ.directSumMap x`. -/
@[simp, grind =] theorem directSumMap_apply (Φ : GradedSectionHom k H M F) (x : ⨁ m : ℤ, M m)
    (m : ℤ) : Φ.directSumMap x m = Φ.hom m (x m) := by rfl

/-- Action of `Φ.directSumMap` on a single homogeneous summand `DirectSum.lof`. -/
@[simp, grind =] theorem directSumMap_lof (Φ : GradedSectionHom k H M F) (m : ℤ) (x : M m) :
    Φ.directSumMap (DirectSum.lof k ℤ M m x) = DirectSum.lof k ℤ F m (Φ.hom m x) :=
  DirectSum.lmap_lof Φ.hom m x

/-- The direct-sum linear map of `GradedSectionHom.id` is `LinearMap.id`. -/
@[simp, grind =] theorem directSumMap_id :
    (id : GradedSectionHom k H M M).directSumMap = LinearMap.id := DirectSum.lmap_id

/-- `GradedSectionHom.directSumMap` preserves composition. -/
@[simp, grind =] theorem directSumMap_comp (Ψ : GradedSectionHom k H M₂ M₃)
    (Φ : GradedSectionHom k H M₁ M₂) :
    (Ψ.comp Φ).directSumMap = Ψ.directSumMap.comp Φ.directSumMap := DirectSum.lmap_comp Φ.hom Ψ.hom

/-- Zero graded section homomorphism. -/
instance instZero : Zero (GradedSectionHom k H M F) := ⟨⟨0, fun _ _ _ _ ↦ by simp⟩⟩

/-- Pointwise sum of graded section homomorphisms. -/
instance instAdd : Add (GradedSectionHom k H M F) :=
  ⟨fun Φ Ψ ↦ ⟨Φ.hom + Ψ.hom, fun n m s x ↦ by simp [Φ.map_hmul, Ψ.map_hmul]⟩⟩

/-- Pointwise negation of a graded section homomorphism. -/
instance instNeg : Neg (GradedSectionHom k H M F) :=
  ⟨fun Φ ↦ ⟨-Φ.hom, fun n m s x ↦ by simp [Φ.map_hmul]⟩⟩

/-- Pointwise difference of graded section homomorphisms. -/
instance instSub : Sub (GradedSectionHom k H M F) :=
  ⟨fun Φ Ψ ↦ ⟨Φ.hom - Ψ.hom, fun n m s x ↦ by simp [Φ.map_hmul, Ψ.map_hmul]⟩⟩

/-- Pointwise `ℕ`-action on graded section homomorphisms. -/
instance instSMulNat : SMul ℕ (GradedSectionHom k H M F) :=
  ⟨fun r Φ ↦ ⟨r • Φ.hom, fun n m s x ↦ by simp [Φ.map_hmul]⟩⟩

/-- Pointwise `ℤ`-action on graded section homomorphisms. -/
instance instSMulInt : SMul ℤ (GradedSectionHom k H M F) :=
  ⟨fun r Φ ↦ ⟨r • Φ.hom, fun n m s x ↦ by simp [Φ.map_hmul]⟩⟩

/-- Pointwise `k`-scalar action on graded section homomorphisms. -/
instance instSMul : SMul k (GradedSectionHom k H M F) :=
  ⟨fun c Φ ↦ ⟨c • Φ.hom, fun n m s x ↦ by simp [Φ.map_hmul]⟩⟩

/-- Pointwise additive commutative group structure on `GradedSectionHom k H M F`. -/
instance instAddCommGroup : AddCommGroup (GradedSectionHom k H M F) :=
  Function.Injective.addCommGroup hom (fun _ _ ↦ GradedSectionHom.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise `k`-module structure on `GradedSectionHom k H M F`. -/
instance instModule : Module k (GradedSectionHom k H M F) :=
  Function.Injective.module k ⟨⟨hom, rfl⟩, fun _ _ ↦ rfl⟩ (fun _ _ ↦ GradedSectionHom.ext)
    (fun _ _ ↦ rfl)

/-- Degree-`m` evaluation of the zero graded section homomorphism. -/
@[simp, grind =] theorem zero_hom_apply (m : ℤ) (x : M m) :
    (0 : GradedSectionHom k H M F).hom m x = 0 := by rfl

/-- Degree-`m` evaluation of the sum of two graded section homomorphisms. -/
@[simp, grind =] theorem add_hom_apply (Φ Ψ : GradedSectionHom k H M F) (m : ℤ) (x : M m) :
    (Φ + Ψ).hom m x = Φ.hom m x + Ψ.hom m x := by rfl

/-- Degree-`m` evaluation of the negation of a graded section homomorphism. -/
@[simp, grind =] theorem neg_hom_apply (Φ : GradedSectionHom k H M F) (m : ℤ) (x : M m) :
    (-Φ).hom m x = -Φ.hom m x := by rfl

/-- Degree-`m` evaluation of the difference of two graded section homomorphisms. -/
@[simp, grind =] theorem sub_hom_apply (Φ Ψ : GradedSectionHom k H M F) (m : ℤ) (x : M m) :
    (Φ - Ψ).hom m x = Φ.hom m x - Ψ.hom m x := by rfl

/-- Degree-`m` evaluation of a scalar multiple of a graded section homomorphism. -/
@[simp, grind =] theorem smul_hom_apply (c : k) (Φ : GradedSectionHom k H M F) (m : ℤ) (x : M m) :
    (c • Φ).hom m x = c • Φ.hom m x := by rfl
end AlgebraicStructure
end GradedSectionHom

namespace GradedSectionEquiv
section API
variable {k : Type*} [CommRing k] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
  {M M₁ M₂ M₃ F : ℤ → Type*}
  [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)] [GradedSectionAction k H M]
  [∀ m, AddCommGroup (M₁ m)] [∀ m, Module k (M₁ m)] [GradedSectionAction k H M₁]
  [∀ m, AddCommGroup (M₂ m)] [∀ m, Module k (M₂ m)] [GradedSectionAction k H M₂]
  [∀ m, AddCommGroup (M₃ m)] [∀ m, Module k (M₃ m)] [GradedSectionAction k H M₃]
  [∀ m, AddCommGroup (F m)] [∀ m, Module k (F m)] [GradedSectionAction k H F]

/-- Underlying forward `GradedSectionHom` of a `GradedSectionEquiv`. -/
def toHom (E : GradedSectionEquiv k H M F) : GradedSectionHom k H M F :=
  ⟨fun m ↦ (E.equiv m).toLinearMap, E.map_hmul⟩

/-- Definitional unfolding of `GradedSectionEquiv.toHom`. -/
theorem toHom_def (E : GradedSectionEquiv k H M F) :
    E.toHom = ⟨fun m ↦ (E.equiv m).toLinearMap, E.map_hmul⟩ := by rfl

/-- Degree-`m` evaluation of `E.toHom`. -/
@[simp, grind =] theorem toHom_hom_apply (E : GradedSectionEquiv k H M F) (m : ℤ) (x : M m) :
    E.toHom.hom m x = E.equiv m x := by rfl

/-- Reflexive graded section equivalence on `M`. -/
def refl : GradedSectionEquiv k H M M := ⟨fun _ ↦ LinearEquiv.refl k _, fun _ _ _ _ ↦ rfl⟩

/-- Definitional unfolding of `GradedSectionEquiv.refl`. -/
theorem refl_def :
    (refl : GradedSectionEquiv k H M M) = ⟨fun _ ↦ LinearEquiv.refl k _, fun _ _ _ _ ↦ rfl⟩ := by
  rfl

/-- Degree-`m` evaluation of `GradedSectionEquiv.refl`. -/
@[simp, grind =] theorem refl_equiv_apply (m : ℤ) (x : M m) :
    (refl : GradedSectionEquiv k H M M).equiv m x = x := by rfl

/-- The underlying homomorphism of `GradedSectionEquiv.refl` is `GradedSectionHom.id`. -/
@[simp, grind =] theorem refl_toHom :
    (refl : GradedSectionEquiv k H M M).toHom = GradedSectionHom.id := by ext m x; rfl

/-- Symmetric inverse of a `GradedSectionEquiv`. -/
def symm (E : GradedSectionEquiv k H M F) : GradedSectionEquiv k H F M :=
  ⟨fun m ↦ (E.equiv m).symm, fun n m s y ↦ (E.equiv ((n : ℤ) + m)).injective <| by
    rw [LinearEquiv.apply_symm_apply, E.map_hmul, LinearEquiv.apply_symm_apply]⟩

/-- Degree-wise unfolding of `GradedSectionEquiv.symm`. -/
theorem symm_def (E : GradedSectionEquiv k H M F) : E.symm.equiv = fun m ↦ (E.equiv m).symm := by
  rfl

/-- Degree-`m` evaluation of `E.symm`. -/
@[simp, grind =] theorem symm_equiv_apply (E : GradedSectionEquiv k H M F) (m : ℤ) (y : F m) :
    E.symm.equiv m y = (E.equiv m).symm y := by rfl

/-- Taking the inverse of a `GradedSectionEquiv` twice returns the original equivalence. -/
@[simp, grind =] theorem symm_symm (E : GradedSectionEquiv k H M F) : E.symm.symm = E := by
  ext m x; rfl

/-- Transitive composition of graded section equivalences. -/
def trans (E₁ : GradedSectionEquiv k H M₁ M₂) (E₂ : GradedSectionEquiv k H M₂ M₃) :
    GradedSectionEquiv k H M₁ M₃ :=
  ⟨fun m ↦ (E₁.equiv m).trans (E₂.equiv m), fun n m s x ↦ by simp [E₁.map_hmul, E₂.map_hmul]⟩

/-- Degree-wise unfolding of `GradedSectionEquiv.trans`. -/
theorem trans_def (E₁ : GradedSectionEquiv k H M₁ M₂) (E₂ : GradedSectionEquiv k H M₂ M₃) :
    (E₁.trans E₂).equiv = fun m ↦ (E₁.equiv m).trans (E₂.equiv m) := by rfl

/-- Degree-`m` evaluation of a composite `GradedSectionEquiv`. -/
@[simp, grind =] theorem trans_equiv_apply (E₁ : GradedSectionEquiv k H M₁ M₂)
    (E₂ : GradedSectionEquiv k H M₂ M₃) (m : ℤ) (x : M₁ m) :
    (E₁.trans E₂).equiv m x = E₂.equiv m (E₁.equiv m x) := by rfl

/-- `GradedSectionEquiv.toHom` sends `E₁.trans E₂` to `E₂.toHom.comp E₁.toHom`. -/
@[simp, grind =] theorem trans_toHom (E₁ : GradedSectionEquiv k H M₁ M₂)
    (E₂ : GradedSectionEquiv k H M₂ M₃) : (E₁.trans E₂).toHom = E₂.toHom.comp E₁.toHom := by
  ext m x; rfl

/-- Composing `E.symm.toHom` with `E.toHom` yields `GradedSectionHom.id`. -/
@[simp, grind =] theorem symm_comp_toHom (E : GradedSectionEquiv k H M F) :
    E.symm.toHom.comp E.toHom = GradedSectionHom.id := by
  ext m x; exact (E.equiv m).symm_apply_apply x

/-- Composing `E.toHom` with `E.symm.toHom` yields `GradedSectionHom.id`. -/
@[simp, grind =] theorem toHom_comp_symm (E : GradedSectionEquiv k H M F) :
    E.toHom.comp E.symm.toHom = GradedSectionHom.id := by
  ext m y; exact (E.equiv m).apply_symm_apply y

/-- Direct-sum `k`-linear equivalence `(⨁ m, M m) ≃ₗ[k] (⨁ m, F m)` induced by `E`. -/
def toDirectSumLinearEquiv (E : GradedSectionEquiv k H M F) : (⨁ m : ℤ, M m) ≃ₗ[k] (⨁ m : ℤ, F m) :=
  LinearEquiv.ofLinearMap E.toHom.directSumMap E.symm.toHom.directSumMap
    (by
      rw [← GradedSectionHom.directSumMap_comp, toHom_comp_symm, GradedSectionHom.directSumMap_id])
    (by
      rw [← GradedSectionHom.directSumMap_comp, symm_comp_toHom, GradedSectionHom.directSumMap_id])

/-- Underlying linear map of `E.toDirectSumLinearEquiv` equals `E.toHom.directSumMap`. -/
theorem toDirectSumLinearEquiv_def (E : GradedSectionEquiv k H M F) :
    E.toDirectSumLinearEquiv.toLinearMap = E.toHom.directSumMap := by rfl

/-- Degree-`m` component of `E.toDirectSumLinearEquiv x`. -/
@[simp, grind =] theorem toDirectSumLinearEquiv_apply (E : GradedSectionEquiv k H M F)
    (x : ⨁ m : ℤ, M m) (m : ℤ) : E.toDirectSumLinearEquiv x m = E.equiv m (x m) := by rfl

/-- Action of `E.toDirectSumLinearEquiv` on a homogeneous summand `DirectSum.lof`. -/
@[simp, grind =] theorem toDirectSumLinearEquiv_lof (E : GradedSectionEquiv k H M F) (m : ℤ)
    (x : M m) : E.toDirectSumLinearEquiv (DirectSum.lof k ℤ M m x) =
      DirectSum.lof k ℤ F m (E.equiv m x) := E.toHom.directSumMap_lof m x

/-- Inverse of `E.toDirectSumLinearEquiv` equals `E.symm.toDirectSumLinearEquiv`. -/
@[simp, grind =] theorem toDirectSumLinearEquiv_symm (E : GradedSectionEquiv k H M F) :
    E.toDirectSumLinearEquiv.symm = E.symm.toDirectSumLinearEquiv := by rfl
end API
end GradedSectionEquiv

section SaturationPredicates
variable (k : Type*) [CommRing k] (H : ℕ → Type*) [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
  (M : ℤ → Type*) [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)] [GradedSectionAction k H M]

/-- High-degree torsion-freeness above integer threshold `N₀ : ℤ`. -/
def IsHighDegreeTorsionFree (N₀ : ℤ) : Prop :=
  ∀ (m : ℤ) (x : M m), (∀ n : ℕ, N₀ ≤ (n : ℤ) + m → ∀ s : H n,
    GradedSectionAction.hmul (k := k) (H := H) n m s x = 0) → x = 0

/-- Characterization of `IsHighDegreeTorsionFree k H M N₀` by its defining implication. -/
@[grind =] theorem isHighDegreeTorsionFree_iff {N₀ : ℤ} :
    IsHighDegreeTorsionFree k H M N₀ ↔ ∀ (m : ℤ) (x : M m),
      (∀ n : ℕ, N₀ ≤ (n : ℤ) + m → ∀ s : H n,
        GradedSectionAction.hmul (k := k) (H := H) n m s x = 0) → x = 0 := Iff.rfl

/-- **`S_+`-torsion-freeness** (irrelevant-torsion-freeness) of `M` over `(k, H)`. -/
def IsIrrelevantTorsionFree : Prop :=
  ∀ (m : ℤ) (x : M m) (n₀ : ℕ), 0 < n₀ →
    (∀ n ≥ n₀, ∀ s : H n, GradedSectionAction.hmul (k := k) (H := H) n m s x = 0) → x = 0

/-- Characterization of `IsIrrelevantTorsionFree k H M` by its defining implication. -/
@[grind =] theorem isIrrelevantTorsionFree_iff : IsIrrelevantTorsionFree k H M ↔
    ∀ (m : ℤ) (x : M m) (n₀ : ℕ), 0 < n₀ →
      (∀ n ≥ n₀, ∀ s : H n, GradedSectionAction.hmul (k := k) (H := H) n m s x = 0) → x = 0 :=
  Iff.rfl
end SaturationPredicates

namespace GradedSectionHom
section HomPredicates
variable {k : Type*} [CommRing k] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
  {M F : ℤ → Type*}
  [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)] [GradedSectionAction k H M]
  [∀ m, AddCommGroup (F m)] [∀ m, Module k (F m)] [GradedSectionAction k H F]

/-- **`S_+`-closedness** of `Φ : GradedSectionHom k H M F`. -/
def IsIrrelevantClosed (Φ : GradedSectionHom k H M F) : Prop :=
  ∀ (m : ℤ) (y : F m) (n₀ : ℕ), 0 < n₀ →
    (∀ n ≥ n₀, ∀ s : H n, GradedSectionAction.hmul (k := k) (H := H) n m s y ∈
      LinearMap.range (Φ.hom ((n : ℤ) + m))) → y ∈ LinearMap.range (Φ.hom m)

/-- Characterization of `Φ.IsIrrelevantClosed` by its defining range condition. -/
@[grind =] theorem isIrrelevantClosed_iff {Φ : GradedSectionHom k H M F} :
    Φ.IsIrrelevantClosed ↔ ∀ (m : ℤ) (y : F m) (n₀ : ℕ), 0 < n₀ →
      (∀ n ≥ n₀, ∀ s : H n, GradedSectionAction.hmul (k := k) (H := H) n m s y ∈
        LinearMap.range (Φ.hom ((n : ℤ) + m))) → y ∈ LinearMap.range (Φ.hom m) := Iff.rfl

/-- **Asymptotic isomorphism** predicate (`Φ.hom m` bijective for all `m ≥ m₀`). -/
def IsAsymptoticIso (Φ : GradedSectionHom k H M F) : Prop :=
  ∃ m₀ : ℤ, ∀ m ≥ m₀, Function.Bijective (Φ.hom m)

/-- Characterization of `Φ.IsAsymptoticIso` as eventual degree-wise bijectivity. -/
@[grind =] theorem isAsymptoticIso_iff {Φ : GradedSectionHom k H M F} :
    Φ.IsAsymptoticIso ↔ ∃ m₀ : ℤ, ∀ m ≥ m₀, Function.Bijective (Φ.hom m) := Iff.rfl

/-- **Saturated section homomorphism** (`S_+`-torsion-free source, `S_+`-closed, asymptotic iso). -/
def IsSaturatedHom (Φ : GradedSectionHom k H M F) : Prop :=
  IsIrrelevantTorsionFree k H M ∧ Φ.IsIrrelevantClosed ∧ Φ.IsAsymptoticIso

/-- Characterization of `Φ.IsSaturatedHom` as torsion-free source, closed, and asymptotic iso. -/
@[grind =] theorem isSaturatedHom_iff {Φ : GradedSectionHom k H M F} :
    Φ.IsSaturatedHom ↔ IsIrrelevantTorsionFree k H M ∧ Φ.IsIrrelevantClosed ∧ Φ.IsAsymptoticIso :=
  Iff.rfl
end HomPredicates
end GradedSectionHom
end DirectSum

namespace DirectSum
section SaturationUniqueness
variable {k : Type*} [CommRing k] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
  {M M₁ M₂ F : ℤ → Type*}
  [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)] [GradedSectionAction k H M]
  [∀ m, AddCommGroup (M₁ m)] [∀ m, Module k (M₁ m)] [GradedSectionAction k H M₁]
  [∀ m, AddCommGroup (M₂ m)] [∀ m, Module k (M₂ m)] [GradedSectionAction k H M₂]
  [∀ m, AddCommGroup (F m)] [∀ m, Module k (F m)] [GradedSectionAction k H F]

/-- **Equivalence of `S_+`-torsion-freeness and uniform high-degree torsion-freeness.** -/
theorem isIrrelevantTorsionFree_iff_forall_isHighDegreeTorsionFree :
    IsIrrelevantTorsionFree k H M ↔ ∀ N₀ : ℤ, IsHighDegreeTorsionFree k H M N₀ :=
  ⟨fun htf N₀ m x hkill ↦
      htf m x (max (N₀ - m).toNat 1) (by omega) fun n _ s ↦ hkill n (by omega) s,
    fun hhigh m x n₀ _ hkill ↦ hhigh ((n₀ : ℤ) + m) m x fun n _ s ↦ hkill n (by omega) s⟩

/-- **`S_+`-torsion-freeness descends along degree-wise injective graded homomorphisms.** -/
theorem IsIrrelevantTorsionFree.of_injective (Φ : GradedSectionHom k H M F)
    (hinj : ∀ m : ℤ, Function.Injective (Φ.hom m)) (htf : IsIrrelevantTorsionFree k H F) :
    IsIrrelevantTorsionFree k H M := fun m x n₀ hn₀ hkill ↦
  hinj m <| (htf m (Φ.hom m x) n₀ hn₀ fun n hn s ↦ by
    rw [← Φ.map_hmul, hkill n hn s, map_zero]).trans (map_zero _).symm

/-- **`S_+`-torsion-freeness is invariant under `GradedSectionEquiv`.** -/
theorem GradedSectionEquiv.isIrrelevantTorsionFree_iff (E : GradedSectionEquiv k H M F) :
    IsIrrelevantTorsionFree k H M ↔ IsIrrelevantTorsionFree k H F :=
  ⟨fun hM ↦ IsIrrelevantTorsionFree.of_injective E.symm.toHom
      (fun m ↦ (E.equiv m).symm.injective) hM,
    fun hF ↦ IsIrrelevantTorsionFree.of_injective E.toHom (fun m ↦ (E.equiv m).injective) hF⟩

namespace GradedSectionHom
/-- Every degree-wise surjective `GradedSectionHom` is `S_+`-closed. -/
theorem IsIrrelevantClosed.of_surjective (Φ : GradedSectionHom k H M F)
    (hsurj : ∀ m : ℤ, Function.Surjective (Φ.hom m)) : Φ.IsIrrelevantClosed :=
  fun m y _ _ _ ↦ LinearMap.mem_range.mpr (hsurj m y)

/-- Every degree-wise bijective `GradedSectionHom` is an asymptotic isomorphism. -/
theorem IsAsymptoticIso.of_bijective (Φ : GradedSectionHom k H M F)
    (hbij : ∀ m : ℤ, Function.Bijective (Φ.hom m)) : Φ.IsAsymptoticIso := ⟨0, fun m _ ↦ hbij m⟩

/-- Every degree-wise bijective `GradedSectionHom` out of an `S_+`-torsion-free module is
saturated. -/
theorem IsSaturatedHom.of_bijective (Φ : GradedSectionHom k H M F)
    (htf : IsIrrelevantTorsionFree k H M) (hbij : ∀ m : ℤ, Function.Bijective (Φ.hom m)) :
    Φ.IsSaturatedHom :=
  ⟨htf, IsIrrelevantClosed.of_surjective Φ fun m ↦ (hbij m).2, IsAsymptoticIso.of_bijective Φ hbij⟩

/-- **Asymptotic isomorphisms out of `S_+`-torsion-free modules are injective in every degree.** -/
theorem IsAsymptoticIso.injective_hom_of_isIrrelevantTorsionFree {Φ : GradedSectionHom k H M F}
    (hasymp : Φ.IsAsymptoticIso) (htf : IsIrrelevantTorsionFree k H M) (m : ℤ) :
    Function.Injective (Φ.hom m) := by
  rcases hasymp with ⟨m₀, hm₀⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
  rw [Submodule.mem_bot]
  refine htf m x (max (m₀ - m).toNat 1) (by omega) fun n _ s ↦ (hm₀ ((n : ℤ) + m) (by omega)).1 ?_
  rw [Φ.map_hmul, hx, map_zero, map_zero]

/-- **`S_+`-closed asymptotic isomorphisms are surjective in every degree.** -/
theorem IsAsymptoticIso.surjective_hom_of_isIrrelevantClosed {Φ : GradedSectionHom k H M F}
    (hasymp : Φ.IsAsymptoticIso) (hcl : Φ.IsIrrelevantClosed) (m : ℤ) :
    Function.Surjective (Φ.hom m) := by
  rcases hasymp with ⟨m₀, hm₀⟩
  exact fun y ↦ LinearMap.mem_range.mp <| hcl m y (max (m₀ - m).toNat 1) (by omega) fun n _ _ ↦
    LinearMap.mem_range.mpr ((hm₀ ((n : ℤ) + m) (by omega)).2 _)

namespace IsSaturatedHom
/-- **Every saturated section homomorphism is bijective in every integer degree.** -/
theorem bijective_hom {Φ : GradedSectionHom k H M F} (hΦ : Φ.IsSaturatedHom) (m : ℤ) :
    Function.Bijective (Φ.hom m) :=
  ⟨hΦ.2.2.injective_hom_of_isIrrelevantTorsionFree hΦ.1 m,
    hΦ.2.2.surjective_hom_of_isIrrelevantClosed hΦ.2.1 m⟩

/-- **Canonical `GradedSectionEquiv` promoted from a saturated section homomorphism `Φ`.** -/
noncomputable def toEquiv {Φ : GradedSectionHom k H M F} (hΦ : Φ.IsSaturatedHom) :
    GradedSectionEquiv k H M F :=
  ⟨fun m ↦ LinearEquiv.ofBijective (Φ.hom m) (hΦ.bijective_hom m), Φ.map_hmul⟩

/-- Definitional unfolding of `IsSaturatedHom.toEquiv`. -/
theorem toEquiv_def {Φ : GradedSectionHom k H M F} (hΦ : Φ.IsSaturatedHom) :
    hΦ.toEquiv = ⟨fun m ↦ LinearEquiv.ofBijective (Φ.hom m) (hΦ.bijective_hom m), Φ.map_hmul⟩ := by
  rfl

/-- The underlying homomorphism of `hΦ.toEquiv` recovers `Φ`. -/
@[simp, grind =] theorem toEquiv_toHom {Φ : GradedSectionHom k H M F} (hΦ : Φ.IsSaturatedHom) :
    hΦ.toEquiv.toHom = Φ := by ext m x; rfl

/-- Degree-`m` evaluation of `hΦ.toEquiv` agrees with `Φ.hom m`. -/
@[simp, grind =] theorem toEquiv_equiv_apply {Φ : GradedSectionHom k H M F} (hΦ : Φ.IsSaturatedHom)
    (m : ℤ) (x : M m) : hΦ.toEquiv.equiv m x = Φ.hom m x := by rfl

/-- Direct-sum `k`-linear equivalence `(⨁ m, M m) ≃ₗ[k] (⨁ m, F m)` induced by `hΦ`. -/
noncomputable def toDirectSumLinearEquiv {Φ : GradedSectionHom k H M F} (hΦ : Φ.IsSaturatedHom) :
    (⨁ m : ℤ, M m) ≃ₗ[k] (⨁ m : ℤ, F m) := hΦ.toEquiv.toDirectSumLinearEquiv

/-- Action of `hΦ.toDirectSumLinearEquiv` on a homogeneous summand `DirectSum.lof`. -/
@[simp, grind =] theorem toDirectSumLinearEquiv_lof {Φ : GradedSectionHom k H M F}
    (hΦ : Φ.IsSaturatedHom) (m : ℤ) (x : M m) :
    hΦ.toDirectSumLinearEquiv (DirectSum.lof k ℤ M m x) = DirectSum.lof k ℤ F m (Φ.hom m x) :=
  hΦ.toEquiv.toDirectSumLinearEquiv_lof m x

/-- **The target of any saturated section homomorphism inherits `S_+`-torsion-freeness.** -/
theorem isIrrelevantTorsionFree_target {Φ : GradedSectionHom k H M F} (hΦ : Φ.IsSaturatedHom) :
    IsIrrelevantTorsionFree k H F := hΦ.toEquiv.isIrrelevantTorsionFree_iff.mp hΦ.1

/-- Canonical intertwining `GradedSectionEquiv` `hΦ₂.toEquiv⁻¹ ∘ hΦ₁.toEquiv`. -/
noncomputable def intertwiningEquiv {Φ₁ : GradedSectionHom k H M₁ F}
    {Φ₂ : GradedSectionHom k H M₂ F} (hΦ₁ : Φ₁.IsSaturatedHom) (hΦ₂ : Φ₂.IsSaturatedHom) :
    GradedSectionEquiv k H M₁ M₂ := hΦ₁.toEquiv.trans hΦ₂.toEquiv.symm

/-- Definitional unfolding of `IsSaturatedHom.intertwiningEquiv`. -/
theorem intertwiningEquiv_def {Φ₁ : GradedSectionHom k H M₁ F}
    {Φ₂ : GradedSectionHom k H M₂ F} (hΦ₁ : Φ₁.IsSaturatedHom) (hΦ₂ : Φ₂.IsSaturatedHom) :
    intertwiningEquiv hΦ₁ hΦ₂ = hΦ₁.toEquiv.trans hΦ₂.toEquiv.symm := by rfl

/-- Degree-`m` evaluation of `intertwiningEquiv hΦ₁ hΦ₂`. -/
@[simp, grind =] theorem intertwiningEquiv_equiv_apply {Φ₁ : GradedSectionHom k H M₁ F}
    {Φ₂ : GradedSectionHom k H M₂ F} (hΦ₁ : Φ₁.IsSaturatedHom) (hΦ₂ : Φ₂.IsSaturatedHom)
    (m : ℤ) (x : M₁ m) :
    (intertwiningEquiv hΦ₁ hΦ₂).equiv m x = (hΦ₂.toEquiv.equiv m).symm (Φ₁.hom m x) := by
  rw [intertwiningEquiv_def, GradedSectionEquiv.trans_equiv_apply,
    GradedSectionEquiv.symm_equiv_apply, toEquiv_equiv_apply]

/-- `intertwiningEquiv hΦ₁ hΦ₂` intertwines `Φ₁` and `Φ₂`. -/
@[simp, grind =] theorem comp_intertwiningEquiv_toHom {Φ₁ : GradedSectionHom k H M₁ F}
    {Φ₂ : GradedSectionHom k H M₂ F} (hΦ₁ : Φ₁.IsSaturatedHom) (hΦ₂ : Φ₂.IsSaturatedHom) :
    Φ₂.comp (intertwiningEquiv hΦ₁ hΦ₂).toHom = Φ₁ := by
  ext m x; rw [comp_hom_apply, GradedSectionEquiv.toHom_hom_apply, intertwiningEquiv_equiv_apply]
  exact (hΦ₂.toEquiv.equiv m).apply_symm_apply (Φ₁.hom m x)

/-- Exact characterization: `Φ₂ ∘ E = Φ₁ ↔ E = intertwiningEquiv hΦ₁ hΦ₂`. -/
theorem comp_toHom_eq_iff {Φ₁ : GradedSectionHom k H M₁ F} {Φ₂ : GradedSectionHom k H M₂ F}
    (hΦ₁ : Φ₁.IsSaturatedHom) (hΦ₂ : Φ₂.IsSaturatedHom) (E : GradedSectionEquiv k H M₁ M₂) :
    Φ₂.comp E.toHom = Φ₁ ↔ E = intertwiningEquiv hΦ₁ hΦ₂ := by
  refine ⟨fun hE ↦ ?_, fun hE ↦ hE ▸ comp_intertwiningEquiv_toHom hΦ₁ hΦ₂⟩
  ext m x; rw [intertwiningEquiv_equiv_apply]
  exact ((hΦ₂.toEquiv.equiv m).symm_apply_apply (E.equiv m x)).symm.trans
    (congrArg (fun Ψ : GradedSectionHom k H M₁ F ↦ (hΦ₂.toEquiv.equiv m).symm (Ψ.hom m x)) hE)

/-- **Uniqueness of saturated section modules.** -/
theorem existsUnique_equiv {Φ₁ : GradedSectionHom k H M₁ F} {Φ₂ : GradedSectionHom k H M₂ F}
    (hΦ₁ : Φ₁.IsSaturatedHom) (hΦ₂ : Φ₂.IsSaturatedHom) :
    ∃! E : GradedSectionEquiv k H M₁ M₂, Φ₂.comp E.toHom = Φ₁ :=
  ⟨intertwiningEquiv hΦ₁ hΦ₂, comp_intertwiningEquiv_toHom hΦ₁ hΦ₂,
    fun E hE ↦ (comp_toHom_eq_iff hΦ₁ hΦ₂ E).mp hE⟩
end IsSaturatedHom
end GradedSectionHom
end SaturationUniqueness

section NormalSectionRings
variable {k : Type*} [CommRing k]

/-- An `ℕ`-indexed family `A` of `k`-submodules `A n ≤ H n` is **asymptotically full** if `A 0 = ⊤`
and `A n = ⊤` for all sufficiently large `n : ℕ`. -/
def IsAsymptoticallyFull {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
    (A : ∀ n : ℕ, Submodule k (H n)) : Prop := A 0 = ⊤ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, A n = ⊤

/-- Characterization of `IsAsymptoticallyFull A` as fullness in degree `0` and large degrees. -/
@[grind =] theorem isAsymptoticallyFull_iff {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    [∀ n, Module k (H n)] {A : ∀ n : ℕ, Submodule k (H n)} :
    IsAsymptoticallyFull A ↔ A 0 = ⊤ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, A n = ⊤ := Iff.rfl

/-- Positive witness: `n ↦ ⊤` is asymptotically full. -/
theorem IsAsymptoticallyFull.top (H : ℕ → Type*) [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)] :
    IsAsymptoticallyFull (fun n : ℕ ↦ (⊤ : Submodule k (H n))) := ⟨rfl, 0, fun _ _ ↦ rfl⟩

/-- Negative witness: when `H 0` is nontrivial, `n ↦ ⊥` is not asymptotically full. -/
theorem not_isAsymptoticallyFull_bot (H : ℕ → Type*) [∀ n, AddCommGroup (H n)]
    [∀ n, Module k (H n)] [Nontrivial (H 0)] :
    ¬ IsAsymptoticallyFull (fun n : ℕ ↦ (⊥ : Submodule k (H n))) := fun h ↦ bot_ne_top h.1

/-- An `ℕ`-indexed family `A` of `k`-submodules `A n ≤ H n` in a graded commutative ring `⨁ n, H n`
is **root-closed** if `((DirectSum.of H n x) ^ m) (m * n) ∈ A (m * n)` (`m > 0`) implies
`x ∈ A n`. -/
def IsRootClosed {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [GCommRing H] [∀ n, Module k (H n)]
    (A : ∀ n : ℕ, Submodule k (H n)) : Prop :=
  ∀ (n m : ℕ), 0 < m → ∀ x : H n, ((DirectSum.of H n x) ^ m) (m * n) ∈ A (m * n) → x ∈ A n

/-- Characterization of `IsRootClosed A` by membership descent from positive powers. -/
@[grind =] theorem isRootClosed_iff {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [GCommRing H]
    [∀ n, Module k (H n)] {A : ∀ n : ℕ, Submodule k (H n)} : IsRootClosed A ↔
      ∀ (n m : ℕ), 0 < m → ∀ x : H n, ((DirectSum.of H n x) ^ m) (m * n) ∈ A (m * n) → x ∈ A n :=
  Iff.rfl

/-- Positive witness: `n ↦ ⊤` is root-closed. -/
theorem IsRootClosed.top (H : ℕ → Type*) [∀ n, AddCommGroup (H n)] [GCommRing H]
    [∀ n, Module k (H n)] : IsRootClosed (fun n : ℕ ↦ (⊤ : Submodule k (H n))) :=
  fun _ _ _ _ _ ↦ Submodule.mem_top

/-- Negative witness: when `H 1` is nontrivial, omitting degree `1` violates `IsRootClosed`. -/
theorem not_isRootClosed_ite_one_bot (H : ℕ → Type*) [∀ n, AddCommGroup (H n)] [GCommRing H]
    [∀ n, Module k (H n)] [Nontrivial (H 1)] :
    ¬ IsRootClosed (fun n : ℕ ↦ if n = 1 then (⊥ : Submodule k (H n)) else ⊤) := by
  intro hroot; obtain ⟨x, hx⟩ := exists_ne (0 : H 1)
  exact hx (by simpa using hroot 1 2 (by decide) x (by simp))

/-- **Uniqueness of root-closed asymptotically full section submodules.** -/
theorem eq_top_of_isRootClosed_of_isAsymptoticallyFull {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    [GCommRing H] [∀ n, Module k (H n)] {A : ∀ n : ℕ, Submodule k (H n)}
    (hroot : IsRootClosed A) (hasymp : IsAsymptoticallyFull A) (n : ℕ) : A n = ⊤ := by
  rcases hasymp with ⟨hA0, n₀, hn₀⟩; rcases n.eq_zero_or_pos with rfl | hn
  · exact hA0
  · rw [eq_top_iff]; intro x _; refine hroot n (max n₀ 1) (by omega) x ?_
    rw [hn₀ (max n₀ 1 * n) ((le_max_left n₀ 1).trans (Nat.le_mul_of_pos_right (max n₀ 1) hn))]
    exact Submodule.mem_top

section EmbeddingEquiv
variable {B H : ℕ → Type*}
  [∀ n, AddCommGroup (B n)] [GCommRing B] [∀ n, Module k (B n)] [GAlgebra k B]
  [∀ n, AddCommGroup (H n)] [GCommRing H] [∀ n, Module k (H n)] [GAlgebra k H]

/-- **Canonical homogeneous `k`-algebra isomorphism from a root-closed asymptotically full graded
embedding.** -/
noncomputable def algEquivOfRootClosedAsymptoticallyFull
    (ι : ∀ n : ℕ, B n →ₗ[k] H n) (hinj : ∀ n : ℕ, Function.Injective (ι n))
    (hone : ι 0 (GradedMonoid.GOne.one : B 0) = (GradedMonoid.GOne.one : H 0))
    (hmul : ∀ (i j : ℕ) (x : B i) (y : B j),
      ι (i + j) (GradedMonoid.GMul.mul x y) = GradedMonoid.GMul.mul (ι i x) (ι j y))
    (hroot : IsRootClosed (fun n : ℕ ↦ LinearMap.range (ι n)))
    (hasymp : IsAsymptoticallyFull (fun n : ℕ ↦ LinearMap.range (ι n))) :
    (⨁ n : ℕ, B n) ≃ₐ[k] (⨁ n : ℕ, H n) :=
  let e : ∀ n : ℕ, B n ≃ₗ[k] H n := fun n ↦ LinearEquiv.ofBijective (ι n) ⟨hinj n,
    LinearMap.range_eq_top.mp (eq_top_of_isRootClosed_of_isAsymptoticallyFull hroot hasymp n)⟩
  let fwd : (⨁ n : ℕ, B n) →ₐ[k] (⨁ n : ℕ, H n) :=
    DirectSum.toAlgebra k B (fun n ↦ (DirectSum.lof k ℕ H n).comp (ι n))
      (by simp [DirectSum.lof_eq_of, hone, DirectSum.one_def])
      (fun {i j} x y ↦ by simp [DirectSum.lof_eq_of, hmul, DirectSum.of_mul_of])
  let invLin : (⨁ n : ℕ, H n) →ₗ[k] (⨁ n : ℕ, B n) := DirectSum.lmap fun n ↦ (e n).symm.toLinearMap
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap fwd.toLinearMap invLin
      (DirectSum.linearMap_ext k fun n ↦ LinearMap.ext fun y ↦ by
        change DirectSum.toModule k ℕ (⨁ d : ℕ, H d) (fun d ↦ (DirectSum.lof k ℕ H d).comp (ι d))
          (invLin (DirectSum.lof k ℕ H n y)) = DirectSum.lof k ℕ H n y
        rw [DirectSum.lmap_lof, DirectSum.toModule_lof, LinearMap.comp_apply]
        exact congrArg (DirectSum.lof k ℕ H n) ((e n).apply_symm_apply y))
      (DirectSum.linearMap_ext k fun n ↦ LinearMap.ext fun x ↦ by
        have hfwd : fwd (DirectSum.lof k ℕ B n x) = DirectSum.lof k ℕ H n (ι n x) := by
          change DirectSum.toModule k ℕ (⨁ d : ℕ, H d)
            (fun d ↦ (DirectSum.lof k ℕ H d).comp (ι d)) (DirectSum.lof k ℕ B n x) = _
          rw [DirectSum.toModule_lof, LinearMap.comp_apply]
        change invLin (fwd (DirectSum.lof k ℕ B n x)) = DirectSum.lof k ℕ B n x
        rw [hfwd, DirectSum.lmap_lof]
        exact congrArg (DirectSum.lof k ℕ B n) ((e n).symm_apply_apply x)))
    fwd.map_one fwd.map_mul

/-- Action of `algEquivOfRootClosedAsymptoticallyFull` on a homogeneous summand `DirectSum.lof`. -/
@[simp, grind =] theorem algEquivOfRootClosedAsymptoticallyFull_lof
    (ι : ∀ n : ℕ, B n →ₗ[k] H n) (hinj : ∀ n : ℕ, Function.Injective (ι n))
    (hone : ι 0 (GradedMonoid.GOne.one : B 0) = (GradedMonoid.GOne.one : H 0))
    (hmul : ∀ (i j : ℕ) (x : B i) (y : B j),
      ι (i + j) (GradedMonoid.GMul.mul x y) = GradedMonoid.GMul.mul (ι i x) (ι j y))
    (hroot : IsRootClosed (fun n : ℕ ↦ LinearMap.range (ι n)))
    (hasymp : IsAsymptoticallyFull (fun n : ℕ ↦ LinearMap.range (ι n))) (n : ℕ) (x : B n) :
    algEquivOfRootClosedAsymptoticallyFull ι hinj hone hmul hroot hasymp
      (DirectSum.lof k ℕ B n x) = DirectSum.lof k ℕ H n (ι n x) := by
  change DirectSum.toModule k ℕ (⨁ d : ℕ, H d)
    (fun d ↦ (DirectSum.lof k ℕ H d).comp (ι d)) (DirectSum.lof k ℕ B n x) = _
  rw [DirectSum.toModule_lof, LinearMap.comp_apply]

/-- Uniqueness of `algEquivOfRootClosedAsymptoticallyFull` on homogeneous summands. -/
theorem eq_algEquivOfRootClosedAsymptoticallyFull
    (ι : ∀ n : ℕ, B n →ₗ[k] H n) (hinj : ∀ n : ℕ, Function.Injective (ι n))
    (hone : ι 0 (GradedMonoid.GOne.one : B 0) = (GradedMonoid.GOne.one : H 0))
    (hmul : ∀ (i j : ℕ) (x : B i) (y : B j),
      ι (i + j) (GradedMonoid.GMul.mul x y) = GradedMonoid.GMul.mul (ι i x) (ι j y))
    (hroot : IsRootClosed (fun n : ℕ ↦ LinearMap.range (ι n)))
    (hasymp : IsAsymptoticallyFull (fun n : ℕ ↦ LinearMap.range (ι n)))
    (ψ : (⨁ n : ℕ, B n) ≃ₐ[k] (⨁ n : ℕ, H n))
    (hψ : ∀ (n : ℕ) (x : B n), ψ (DirectSum.lof k ℕ B n x) = DirectSum.lof k ℕ H n (ι n x)) :
    ψ = algEquivOfRootClosedAsymptoticallyFull ι hinj hone hmul hroot hasymp := by
  apply AlgEquiv.toLinearEquiv_injective; apply LinearEquiv.toLinearMap_injective
  exact DirectSum.linearMap_ext k fun n ↦ LinearMap.ext fun x ↦ (hψ n x).trans
    (algEquivOfRootClosedAsymptoticallyFull_lof ι hinj hone hmul hroot hasymp n x).symm

/-- **Existence and uniqueness of the homogeneous `k`-algebra isomorphism induced by a root-closed
asymptotically full graded embedding.** -/
theorem existsUnique_algEquiv_of_rootClosed_asymptoticallyFull
    (ι : ∀ n : ℕ, B n →ₗ[k] H n) (hinj : ∀ n : ℕ, Function.Injective (ι n))
    (hone : ι 0 (GradedMonoid.GOne.one : B 0) = (GradedMonoid.GOne.one : H 0))
    (hmul : ∀ (i j : ℕ) (x : B i) (y : B j),
      ι (i + j) (GradedMonoid.GMul.mul x y) = GradedMonoid.GMul.mul (ι i x) (ι j y))
    (hroot : IsRootClosed (fun n : ℕ ↦ LinearMap.range (ι n)))
    (hasymp : IsAsymptoticallyFull (fun n : ℕ ↦ LinearMap.range (ι n))) :
    ∃! ψ : (⨁ n : ℕ, B n) ≃ₐ[k] (⨁ n : ℕ, H n),
      ∀ (n : ℕ) (x : B n), ψ (DirectSum.lof k ℕ B n x) = DirectSum.lof k ℕ H n (ι n x) :=
  ⟨algEquivOfRootClosedAsymptoticallyFull ι hinj hone hmul hroot hasymp,
    algEquivOfRootClosedAsymptoticallyFull_lof ι hinj hone hmul hroot hasymp,
    eq_algEquivOfRootClosedAsymptoticallyFull ι hinj hone hmul hroot hasymp⟩
end EmbeddingEquiv
end NormalSectionRings

section ShiftedEvaluationAndCoproducts
/-- Predicate class asserting that `GradedSectionAction k H M` is unital and associative. -/
class IsUnitalGradedSectionAction (k : Type*) [CommRing k]
    (H : ℕ → Type*) [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
    [GradedMonoid.GOne H] [GradedMonoid.GMul H]
    (M : ℤ → Type*) [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)]
    [GradedSectionAction k H M] : Prop where
  /-- Action of `1 : H 0` is the identity in `GradedMonoid M`. -/
  one_hmul (m : ℤ) (x : M m) :
    GradedMonoid.mk (((0 : ℕ) : ℤ) + m)
        (GradedSectionAction.hmul (k := k) (H := H) 0 m GradedMonoid.GOne.one x) =
      GradedMonoid.mk m x
  /-- Associativity of homogeneous multiplication in `GradedMonoid M`. -/
  mul_hmul (n₁ n₂ : ℕ) (m : ℤ) (s₁ : H n₁) (s₂ : H n₂) (x : M m) :
    GradedMonoid.mk (((n₁ + n₂ : ℕ) : ℤ) + m)
        (GradedSectionAction.hmul (k := k) (H := H) (n₁ + n₂) m (GradedMonoid.GMul.mul s₁ s₂) x) =
      GradedMonoid.mk ((n₁ : ℤ) + ((n₂ : ℤ) + m))
        (GradedSectionAction.hmul (k := k) (H := H) n₁ ((n₂ : ℤ) + m) s₁
          (GradedSectionAction.hmul (k := k) (H := H) n₂ m s₂ x))

/-- Zero-below-`0` extension `H^{\mathrm{ext}} : ℤ → Type*` (`H n` on `ℕ`, `PUnit` below `0`). -/
@[expose] def GradedNatExt (H : ℕ → Type u) : ℤ → Type u
  | Int.ofNat n => H n
  | Int.negSucc _ => PUnit

/-- Value of `GradedNatExt H` on `Int.ofNat n`. -/
@[grind =] theorem GradedNatExt_ofNat (H : ℕ → Type u) (n : ℕ) :
    GradedNatExt H (Int.ofNat n) = H n := rfl

/-- Value of `GradedNatExt H` on a nonnegative integer `(n : ℤ)`. -/
@[simp, grind =] theorem GradedNatExt_natCast (H : ℕ → Type u) (n : ℕ) :
    GradedNatExt H (n : ℤ) = H n := rfl

/-- Value of `GradedNatExt H` on a negative integer `Int.negSucc n`. -/
@[simp, grind =] theorem GradedNatExt_negSucc (H : ℕ → Type u) (n : ℕ) :
    GradedNatExt H (Int.negSucc n) = PUnit := rfl

/-- Additive group structure on `GradedNatExt H m`. -/
instance instAddCommGroupGradedNatExt {H : ℕ → Type u} [∀ n, AddCommGroup (H n)] :
    ∀ m : ℤ, AddCommGroup (GradedNatExt H m)
  | Int.ofNat n => inferInstanceAs (AddCommGroup (H n))
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)

/-- `k`-module structure on `GradedNatExt H m`. -/
instance instModuleGradedNatExt {k : Type*} [CommRing k] {H : ℕ → Type u}
    [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)] : ∀ m : ℤ, Module k (GradedNatExt H m)
  | Int.ofNat n => inferInstanceAs (Module k (H n))
  | Int.negSucc _ => inferInstanceAs (Module k PUnit)

/-- Negative pieces of `GradedNatExt H` are subsingletons. -/
instance instSubsingletonGradedNatExtNegSucc {H : ℕ → Type u} (n : ℕ) :
    Subsingleton (GradedNatExt H (Int.negSucc n)) := inferInstanceAs (Subsingleton PUnit)

private lemma subsingleton_gradedNatExt_of_neg {H : ℕ → Type u} {z : ℤ} (hz : z < 0) :
    Subsingleton (GradedNatExt H z) := by
  cases z with
  | ofNat n => exact absurd hz (Int.not_lt.mpr (Int.natCast_nonneg n))
  | negSucc _ => infer_instance

private lemma zero_heq {F : ℤ → Type*} [∀ m, Zero (F m)] {z₁ z₂ : ℤ} (h : z₁ = z₂) :
    (0 : F z₁) ≍ (0 : F z₂) := by subst h; rfl

/-- Shifted `ℤ`-graded family `M[-d]` (`m ↦ M (m - d)`). -/
abbrev GradedShift (M : ℤ → Type u) (d m : ℤ) : Type u := M (m - d)

/-- Definitional unfolding of `GradedShift M d m`. -/
theorem GradedShift_def (M : ℤ → Type u) (d m : ℤ) : GradedShift M d m = M (m - d) := rfl

/-- `k`-linear transport along an index equality `i = j` in a family `F : ι → Type u`. -/
def castIndexLinearMap {k : Type*} [CommRing k] {ι : Type*} (F : ι → Type u)
    [∀ i, AddCommGroup (F i)] [∀ i, Module k (F i)] {i j : ι} (h : i = j) : F i →ₗ[k] F j where
  toFun x := cast (congrArg F h) x
  map_add' _ _ := by subst h; rfl
  map_smul' _ _ := by subst h; rfl

private lemma castIndexLinearMap_heq {k : Type*} [CommRing k] {ι : Type*} (F : ι → Type u)
    [∀ i, AddCommGroup (F i)] [∀ i, Module k (F i)] {i j : ι} (h : i = j) (x : F i) :
    castIndexLinearMap (k := k) F h x ≍ x := by subst h; rfl

/-- Canonical degree-`d` unit `1 : GradedShift (GradedNatExt H) d d` transported from `1 : H 0`. -/
instance instOneGradedShiftNatExt {H : ℕ → Type u} [GradedMonoid.GOne H] (d : ℤ) :
    One (GradedShift (GradedNatExt H) d d) :=
  ⟨cast (congrArg (GradedNatExt H) (sub_self d).symm) (GradedMonoid.GOne.one : H 0)⟩

section NatExtAction
variable {k : Type*} [CommRing k] {H : ℕ → Type u} [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
  [GSemiring H] [GAlgebra k H]

/-- Homogeneous multiplication bilinear map on `GradedNatExt H`. -/
def natExtHmul (n : ℕ) : ∀ m : ℤ, H n →ₗ[k] GradedNatExt H m →ₗ[k] GradedNatExt H ((n : ℤ) + m)
  | Int.ofNat l =>
    { toFun := fun s ↦ (castIndexLinearMap (k := k) (GradedNatExt H) (Int.natCast_add n l)).comp
        ((DirectSum.gMulLHom k H (i := n) (j := l)) s)
      map_add' := fun _ _ ↦ by rw [map_add]; exact LinearMap.comp_add _ _ _
      map_smul' := fun r _ ↦ by rw [RingHom.id_apply, map_smul]; exact LinearMap.comp_smul _ r _ }
  | Int.negSucc _ => 0

/-- Canonical `GradedSectionAction` on `GradedNatExt H` induced by homogeneous multiplication. -/
instance instGradedSectionActionNatExt : GradedSectionAction k H (GradedNatExt H) := ⟨natExtHmul⟩

/-- Unitality and associativity of the canonical `GradedSectionAction` on `GradedNatExt H`. -/
instance instIsUnitalGradedSectionActionNatExt :
    IsUnitalGradedSectionAction k H (GradedNatExt H) where
  one_hmul m x := by
    cases m with
    | ofNat l =>
      have h1 := GradedMonoid.GMonoid.one_mul (GradedMonoid.mk l (x : H l))
      exact Sigma.ext (zero_add (Int.ofNat l)) ((castIndexLinearMap_heq (k := k) (GradedNatExt H)
        (Int.natCast_add 0 l) _).trans (Sigma.mk.inj h1).2)
    | negSucc l =>
      have h0 : ((0 : ℕ) : ℤ) + Int.negSucc l = Int.negSucc l := zero_add _
      have := subsingleton_gradedNatExt_of_neg (H := H)
        (by omega : ((0 : ℕ) : ℤ) + Int.negSucc l < 0)
      exact Sigma.ext h0 (Subsingleton.helim (congrArg (GradedNatExt H) h0) _ _)
  mul_hmul n₁ n₂ m s₁ s₂ x := by
    cases m with
    | ofNat l =>
      have hmul := GradedMonoid.GMonoid.mul_assoc (GradedMonoid.mk n₁ s₁)
        (GradedMonoid.mk n₂ s₂) (GradedMonoid.mk l (x : H l))
      have hfst : (((n₁ + n₂ : ℕ) : ℤ) + Int.ofNat l) = (n₁ : ℤ) + ((n₂ : ℤ) + Int.ofNat l) := by
        change ((n₁ + n₂ : ℕ) : ℤ) + (l : ℤ) = (n₁ : ℤ) + ((n₂ : ℤ) + (l : ℤ)); omega
      refine Sigma.ext hfst ((castIndexLinearMap_heq (k := k) (GradedNatExt H)
        (Int.natCast_add (n₁ + n₂) l) _).trans ((Sigma.mk.inj hmul).2.trans ?_))
      change GradedMonoid.GMul.mul s₁ (GradedMonoid.GMul.mul s₂ (x : H l)) ≍
        natExtHmul (k := k) n₁ ((n₂ : ℤ) + Int.ofNat l) s₁
          (castIndexLinearMap (k := k) (GradedNatExt H) (Int.natCast_add n₂ l)
            (GradedMonoid.GMul.mul s₂ (x : H l)))
      generalize GradedMonoid.GMul.mul s₂ (x : H l) = y
      have hstep : ∀ (z : ℤ) (hz : Int.ofNat (n₂ + l) = z), GradedMonoid.GMul.mul s₁ y ≍
          natExtHmul (k := k) n₁ z s₁ (castIndexLinearMap (k := k) (GradedNatExt H) hz y) := by
        intro z hz; subst hz
        exact (castIndexLinearMap_heq (k := k) (GradedNatExt H)
          (Int.natCast_add n₁ (n₂ + l)) _).symm
      exact hstep _ (Int.natCast_add n₂ l)
    | negSucc l =>
      have hfst : (((n₁ + n₂ : ℕ) : ℤ) + Int.negSucc l) =
          (n₁ : ℤ) + ((n₂ : ℤ) + Int.negSucc l) := by omega
      refine Sigma.ext hfst ?_
      change natExtHmul (k := k) (n₁ + n₂) (Int.negSucc l) (GradedMonoid.GMul.mul s₁ s₂) x ≍
        natExtHmul (k := k) n₁ ((n₂ : ℤ) + Int.negSucc l) s₁
          (natExtHmul (k := k) n₂ (Int.negSucc l) s₂ x)
      have hlhs : natExtHmul (k := k) (n₁ + n₂) (Int.negSucc l)
          (GradedMonoid.GMul.mul s₁ s₂) x = 0 := rfl
      have hrhs0 : natExtHmul (k := k) n₂ (Int.negSucc l) s₂ x = 0 := rfl
      rw [hlhs, hrhs0, map_zero]; exact zero_heq hfst
end NatExtAction

section ShiftAction
variable {k : Type*} [CommRing k] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
  {M : ℤ → Type u} [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)] [GradedSectionAction k H M]

/-- Shifted homogeneous multiplication bilinear map on `GradedShift M d`. -/
def shiftHmul (d : ℤ) (n : ℕ) (m : ℤ) :
    H n →ₗ[k] GradedShift M d m →ₗ[k] GradedShift M d ((n : ℤ) + m) where
  toFun s := (castIndexLinearMap (k := k) M (by omega : (n : ℤ) + (m - d) = (n : ℤ) + m - d)).comp
    (GradedSectionAction.hmul (k := k) (H := H) (M := M) n (m - d) s)
  map_add' _ _ := by rw [map_add]; exact LinearMap.comp_add _ _ _
  map_smul' r _ := by rw [RingHom.id_apply, map_smul]; exact LinearMap.comp_smul _ r _

/-- Canonical shifted `GradedSectionAction` on `GradedShift M d`. -/
instance instGradedSectionActionShift (d : ℤ) : GradedSectionAction k H (GradedShift M d) :=
  ⟨shiftHmul d⟩

/-- Shifted graded modules preserve `IsUnitalGradedSectionAction`. -/
instance instIsUnitalGradedSectionActionShift [GradedMonoid.GOne H] [GradedMonoid.GMul H]
    [IsUnitalGradedSectionAction k H M] (d : ℤ) :
    IsUnitalGradedSectionAction k H (GradedShift M d) where
  one_hmul m x := by
    have h1 := IsUnitalGradedSectionAction.one_hmul (k := k) (H := H) (M := M) (m - d) x
    refine Sigma.ext (zero_add m) ?_
    change shiftHmul (k := k) (H := H) (M := M) d 0 m GradedMonoid.GOne.one x ≍ x
    exact (castIndexLinearMap_heq (k := k) M
      (by omega : ((0 : ℕ) : ℤ) + (m - d) = ((0 : ℕ) : ℤ) + m - d) _).trans (Sigma.mk.inj h1).2
  mul_hmul n₁ n₂ m s₁ s₂ x := by
    have hmul := IsUnitalGradedSectionAction.mul_hmul (k := k) (H := H) (M := M)
      n₁ n₂ (m - d) s₁ s₂ x
    have hfst : (((n₁ + n₂ : ℕ) : ℤ) + m) = (n₁ : ℤ) + ((n₂ : ℤ) + m) := by omega
    refine Sigma.ext hfst ?_
    change shiftHmul (k := k) (H := H) (M := M) d (n₁ + n₂) m (GradedMonoid.GMul.mul s₁ s₂) x ≍
      shiftHmul (k := k) (H := H) (M := M) d n₁ ((n₂ : ℤ) + m) s₁
        (shiftHmul (k := k) (H := H) (M := M) d n₂ m s₂ x)
    refine (castIndexLinearMap_heq (k := k) M
      (by omega : (((n₁ + n₂ : ℕ) : ℤ) + (m - d)) = (((n₁ + n₂ : ℕ) : ℤ) + m) - d) _).trans
      ((Sigma.mk.inj hmul).2.trans ?_)
    refine ((castIndexLinearMap_heq (k := k) M
      (by omega : (n₁ : ℤ) + (((n₂ : ℤ) + m) - d) = ((n₁ : ℤ) + ((n₂ : ℤ) + m)) - d) _).trans
      ?_).symm
    change GradedSectionAction.hmul (k := k) (H := H) (M := M) n₁ (((n₂ : ℤ) + m) - d) s₁
        (castIndexLinearMap (k := k) M (by omega : (n₂ : ℤ) + (m - d) = ((n₂ : ℤ) + m) - d)
          (GradedSectionAction.hmul (k := k) (H := H) (M := M) n₂ (m - d) s₂ x)) ≍
      GradedSectionAction.hmul (k := k) (H := H) (M := M) n₁ ((n₂ : ℤ) + (m - d)) s₁
        (GradedSectionAction.hmul (k := k) (H := H) (M := M) n₂ (m - d) s₂ x)
    generalize GradedSectionAction.hmul (k := k) (H := H) (M := M) n₂ (m - d) s₂ x = y
    have hstep : ∀ (z : ℤ) (hz : (n₂ : ℤ) + (m - d) = z),
        GradedSectionAction.hmul (k := k) (H := H) (M := M) n₁ z s₁
          (castIndexLinearMap (k := k) M hz y) ≍
        GradedSectionAction.hmul (k := k) (H := H) (M := M) n₁ ((n₂ : ℤ) + (m - d)) s₁ y := by
      intro z hz; subst hz; rfl
    exact hstep (((n₂ : ℤ) + m) - d) (by omega)
end ShiftAction

section ShiftedNatExtHom
variable (k : Type*) [CommRing k] (H : ℕ → Type u) [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
  (G : ℤ → Type v) [∀ m, AddCommGroup (G m)] [∀ m, Module k (G m)] [GradedSectionAction k H G]

private def natExtLinearMap (d : ℤ) (g : G d) : ∀ z : ℤ, GradedNatExt H z →ₗ[k] G (z + d)
  | Int.ofNat n => (GradedSectionAction.hmul (k := k) (H := H) n d).flip g
  | Int.negSucc _ => 0

private def shiftedNatExtHomFrom [GSemiring H] [GAlgebra k H] [IsUnitalGradedSectionAction k H G]
    (d : ℤ) (g : G d) : GradedSectionHom k H (GradedShift (GradedNatExt H) d) G where
  hom m := (castIndexLinearMap (k := k) G (sub_add_cancel m d)).comp
    (natExtLinearMap k H G d g (m - d))
  map_hmul n m s x := by
    change castIndexLinearMap (k := k) G (sub_add_cancel ((n : ℤ) + m) d)
        (natExtLinearMap k H G d g ((n : ℤ) + m - d)
          (shiftHmul (k := k) (H := H) (M := GradedNatExt H) d n m s x)) =
      GradedSectionAction.hmul (k := k) (H := H) n m s
        (castIndexLinearMap (k := k) G (sub_add_cancel m d)
          (natExtLinearMap k H G d g (m - d) x))
    have hsub : (n : ℤ) + (m - d) = (n : ℤ) + m - d := by omega
    have hshift : natExtLinearMap k H G d g ((n : ℤ) + m - d)
        (shiftHmul (k := k) (H := H) (M := GradedNatExt H) d n m s x) ≍
        natExtLinearMap k H G d g ((n : ℤ) + (m - d)) (natExtHmul (k := k) n (m - d) s x) := by
      change natExtLinearMap k H G d g ((n : ℤ) + m - d)
          (castIndexLinearMap (k := k) (GradedNatExt H) hsub
            (natExtHmul (k := k) n (m - d) s x)) ≍ _
      generalize natExtHmul (k := k) n (m - d) s x = y
      have hstep : ∀ (w : ℤ) (hw : (n : ℤ) + (m - d) = w),
          natExtLinearMap k H G d g w (castIndexLinearMap (k := k) (GradedNatExt H) hw y) ≍
            natExtLinearMap k H G d g ((n : ℤ) + (m - d)) y := by intro w hw; subst hw; rfl
      exact hstep _ hsub
    apply eq_of_heq
    refine (castIndexLinearMap_heq (k := k) G (sub_add_cancel ((n : ℤ) + m) d) _).trans
      (hshift.trans ?_)
    have hrhs : GradedSectionAction.hmul (k := k) (H := H) n m s
        (castIndexLinearMap (k := k) G (sub_add_cancel m d)
          (natExtLinearMap k H G d g (m - d) x)) ≍
        GradedSectionAction.hmul (k := k) (H := H) n (m - d + d) s
          (natExtLinearMap k H G d g (m - d) x) := by
      generalize natExtLinearMap k H G d g (m - d) x = y
      have hstep : ∀ (w : ℤ) (hw : m - d + d = w),
          GradedSectionAction.hmul (k := k) (H := H) n w s (castIndexLinearMap (k := k) G hw y) ≍
            GradedSectionAction.hmul (k := k) (H := H) n (m - d + d) s y := by
        intro w hw; subst hw; rfl
      exact hstep m (sub_add_cancel m d)
    refine HEq.trans ?_ hrhs.symm
    have hmain : ∀ (z : ℤ) (w : GradedNatExt H z),
        natExtLinearMap k H G d g ((n : ℤ) + z) (natExtHmul (k := k) n z s w) ≍
        GradedSectionAction.hmul (k := k) (H := H) n (z + d) s (natExtLinearMap k H G d g z w) := by
      intro z w; cases z with
      | ofNat l =>
        have hnl : ((n + l : ℕ) : ℤ) = (n : ℤ) + Int.ofNat l := Int.natCast_add n l
        have hlhs2 : natExtLinearMap k H G d g ((n : ℤ) + Int.ofNat l)
            (natExtHmul (k := k) n (Int.ofNat l) s w) ≍
            natExtLinearMap k H G d g (Int.ofNat (n + l))
              (GradedMonoid.GMul.mul s (w : H l)) := by
          change natExtLinearMap k H G d g ((n : ℤ) + Int.ofNat l)
              (castIndexLinearMap (k := k) (GradedNatExt H) hnl
                (GradedMonoid.GMul.mul s (w : H l))) ≍ _
          generalize GradedMonoid.GMul.mul s (w : H l) = y
          have hstep : ∀ (z' : ℤ) (hz' : Int.ofNat (n + l) = z'),
              natExtLinearMap k H G d g z' (castIndexLinearMap (k := k) (GradedNatExt H) hz' y) ≍
                natExtLinearMap k H G d g (Int.ofNat (n + l)) y := by intro z' hz'; subst hz'; rfl
          exact hstep _ hnl
        exact hlhs2.trans (Sigma.mk.inj
          (IsUnitalGradedSectionAction.mul_hmul (k := k) (H := H) n l d s (w : H l) g)).2
      | negSucc l =>
        rw [Subsingleton.elim w 0, map_zero, map_zero, map_zero, map_zero]
        exact zero_heq (by omega)
    exact hmain (m - d) x

/-- **Shifted evaluation equivalence (`Hom^gr(H^ext[-d], G) ≃ₗ[k] G d`).** -/
def shiftedNatExtHomEquiv [GSemiring H] [GAlgebra k H] [IsUnitalGradedSectionAction k H G]
    (d : ℤ) : GradedSectionHom k H (GradedShift (GradedNatExt H) d) G ≃ₗ[k] G d where
  toFun Φ := Φ.hom d 1
  invFun g := shiftedNatExtHomFrom k H G d g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv Φ := by
    ext m x
    change castIndexLinearMap (k := k) G (sub_add_cancel m d)
        (natExtLinearMap k H G d (Φ.hom d 1) (m - d) x) = Φ.hom m x
    apply eq_of_heq
    refine (castIndexLinearMap_heq (k := k) G (sub_add_cancel m d) _).trans ?_
    have hmain : ∀ (z : ℤ) (hm : m - d = z) (w : GradedNatExt H z), w ≍ x →
        natExtLinearMap k H G d (Φ.hom d 1) z w ≍ Φ.hom m x := by
      intro z hm w hwx; cases z with
      | ofNat n =>
        have hmd : (n : ℤ) + d = m := by have hmn : m - d = (n : ℤ) := hm; omega
        subst hmd
        let y : H n := w
        change GradedSectionAction.hmul (k := k) (H := H) n d y (Φ.hom d 1) ≍
          Φ.hom ((n : ℤ) + d) x
        rw [← Φ.map_hmul]
        apply heq_of_eq; congr 1; apply eq_of_heq
        change shiftHmul (k := k) (H := H) (M := GradedNatExt H) d n d y
            (1 : GradedShift (GradedNatExt H) d d) ≍ x
        refine (castIndexLinearMap_heq (k := k) (GradedNatExt H)
          (by omega : (n : ℤ) + (d - d) = (n : ℤ) + d - d) _).trans ?_
        have hstep : ∀ (z₀ : ℤ) (hz₀ : Int.ofNat 0 = z₀),
            natExtHmul (k := k) n z₀ y
              (cast (congrArg (GradedNatExt H) hz₀) (GradedMonoid.GOne.one : H 0)) ≍ y := by
          intro z₀ hz₀; subst hz₀
          have hmul1 := GradedMonoid.GMonoid.mul_one (GradedMonoid.mk n y)
          exact (castIndexLinearMap_heq (k := k) (GradedNatExt H)
            (Int.natCast_add n 0) _).trans (Sigma.mk.inj hmul1).2
        exact (hstep (d - d) (sub_self d).symm).trans hwx
      | negSucc n =>
        have hx0 : x = 0 := by
          have : Subsingleton (GradedNatExt H (m - d)) := by rw [hm]; infer_instance
          exact Subsingleton.elim x 0
        rw [Subsingleton.elim w 0, hx0, map_zero, map_zero]; exact zero_heq (by omega)
    exact hmain (m - d) rfl x HEq.rfl
  right_inv g := by
    change castIndexLinearMap (k := k) G (sub_add_cancel d d)
        (natExtLinearMap k H G d g (d - d) (1 : GradedShift (GradedNatExt H) d d)) = g
    apply eq_of_heq
    refine (castIndexLinearMap_heq (k := k) G (sub_add_cancel d d) _).trans ?_
    have hstep : ∀ (z : ℤ) (hz : Int.ofNat 0 = z),
        natExtLinearMap k H G d g z
          (cast (congrArg (GradedNatExt H) hz) (GradedMonoid.GOne.one : H 0)) ≍ g := by
      intro z hz; subst hz
      exact (Sigma.mk.inj (IsUnitalGradedSectionAction.one_hmul (k := k) (H := H) d g)).2
    exact hstep (d - d) (sub_self d).symm

/-- Evaluation of `shiftedNatExtHomEquiv k H G d` at `Φ` yields `Φ.hom d 1`. -/
@[simp, grind =] theorem shiftedNatExtHomEquiv_apply [GSemiring H] [GAlgebra k H]
    [IsUnitalGradedSectionAction k H G] (d : ℤ)
    (Φ : GradedSectionHom k H (GradedShift (GradedNatExt H) d) G) :
    shiftedNatExtHomEquiv k H G d Φ = Φ.hom d 1 := by rfl
end ShiftedNatExtHom

section Coproducts
variable {k : Type*} [CommRing k] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
  {J : Type*} (M : J → ℤ → Type*) [∀ j m, AddCommGroup (M j m)] [∀ j m, Module k (M j m)]
  [∀ j, GradedSectionAction k H (M j)]

/-- Degree-wise direct sum `m ↦ ⨁ j : J, M j m` of an indexed family of graded section modules. -/
instance instGradedSectionActionDirectSum :
    GradedSectionAction k H (fun m : ℤ ↦ ⨁ j : J, M j m) where
  hmul n m :=
    { toFun := fun s ↦ DirectSum.lmap fun _ ↦ GradedSectionAction.hmul (k := k) (H := H) n m s
      map_add' := fun _ _ ↦ by
        ext x j; simp only [LinearMap.add_apply, DirectSum.lmap_apply, DirectSum.add_apply, map_add]
      map_smul' := fun _ _ ↦ by
        ext x j; simp only [RingHom.id_apply, LinearMap.smul_apply, DirectSum.lmap_apply,
          DirectSum.smul_apply, map_smul] }

/-- Single-summand graded inclusion `M j → ⨁ i : J, M i` for `[DecidableEq J]`. -/
def GradedSectionHom.lof [inst : DecidableEq J] (j : J) :
    GradedSectionHom k H (M j) (fun m : ℤ ↦ ⨁ i : J, M i m) :=
  ⟨fun m ↦ DirectSum.lof k J (fun i ↦ M i m) j, fun n m s x ↦
    (DirectSum.lmap_lof (fun _ ↦ GradedSectionAction.hmul (k := k) (H := H) n m s) j x).symm⟩

/-- Degree-`m` evaluation of the single-summand inclusion `GradedSectionHom.lof`. -/
@[simp, grind =] theorem GradedSectionHom.lof_hom_apply [inst : DecidableEq J] (j : J) (m : ℤ)
    (x : M j m) :
    (GradedSectionHom.lof (k := k) (H := H) M j).hom m x = DirectSum.lof k J (fun i ↦ M i m) j x :=
  by rfl

/-- **Indexed coproduct universal property for `GradedSectionHom`.** -/
noncomputable def GradedSectionHom.directSumLeftEquiv
    (G : ℤ → Type*) [∀ m, AddCommGroup (G m)] [∀ m, Module k (G m)] [GradedSectionAction k H G] :
    GradedSectionHom k H (fun m : ℤ ↦ ⨁ j : J, M j m) G ≃ₗ[k]
      ∀ j : J, GradedSectionHom k H (M j) G := by
  classical
  exact
    { toFun := fun Φ j ↦ Φ.comp (GradedSectionHom.lof M j)
      invFun := fun ψ ↦
        { hom := fun m ↦ DirectSum.toModule k J (G m) fun j ↦ (ψ j).hom m
          map_hmul := fun n m s x ↦ by
            induction x using DirectSum.induction_on with
            | zero => simp
            | of j xj =>
              change DirectSum.toModule k J (G ((n : ℤ) + m)) (fun i ↦ (ψ i).hom ((n : ℤ) + m))
                  (DirectSum.lmap (fun _ ↦ GradedSectionAction.hmul (k := k) (H := H) n m s)
                    (DirectSum.lof k J (fun i ↦ M i m) j xj)) =
                GradedSectionAction.hmul (k := k) (H := H) n m s
                  (DirectSum.toModule k J (G m) (fun i ↦ (ψ i).hom m)
                    (DirectSum.lof k J (fun i ↦ M i m) j xj))
              rw [DirectSum.lmap_lof, DirectSum.toModule_lof, DirectSum.toModule_lof,
                (ψ j).map_hmul]
            | add _ _ hx hy => simp only [map_add, hx, hy] }
      map_add' := fun _ _ ↦ by funext j; ext m x; rfl
      map_smul' := fun _ _ ↦ by funext j; ext m x; rfl
      left_inv := fun Φ ↦ GradedSectionHom.ext (funext fun m ↦
        DirectSum.linearMap_ext k fun j ↦ LinearMap.ext fun xj ↦ by
          change (DirectSum.toModule k J (G m)
              (fun i ↦ (Φ.hom m).comp (DirectSum.lof k J (fun i' ↦ M i' m) i)))
              (DirectSum.lof k J (fun i' ↦ M i' m) j xj) =
            Φ.hom m (DirectSum.lof k J (fun i' ↦ M i' m) j xj)
          rw [DirectSum.toModule_lof, LinearMap.comp_apply])
      right_inv := fun ψ ↦ funext fun j ↦ GradedSectionHom.ext (funext fun m ↦
        LinearMap.ext fun x ↦
          DirectSum.toModule_lof k (M := fun i ↦ M i m) (φ := fun i ↦ (ψ i).hom m) j x) }

/-- Degree-`m` evaluation of `GradedSectionHom.directSumLeftEquiv` on summand `j`. -/
@[simp, grind =] theorem GradedSectionHom.directSumLeftEquiv_hom_apply [DecidableEq J]
    (G : ℤ → Type*) [∀ m, AddCommGroup (G m)] [∀ m, Module k (G m)] [GradedSectionAction k H G]
    (Φ : GradedSectionHom k H (fun m : ℤ ↦ ⨁ j : J, M j m) G) (j : J) (m : ℤ) (x : M j m) :
    (GradedSectionHom.directSumLeftEquiv M G Φ j).hom m x =
      Φ.hom m (DirectSum.lof k J (fun i ↦ M i m) j x) := by
  change Φ.hom m ((GradedSectionHom.lof (k := k) (H := H) (inst := Classical.decEq J) M j).hom m x)
    = Φ.hom m (DirectSum.lof k J (fun i ↦ M i m) j x)
  congr 1
  rw [GradedSectionHom.lof_hom_apply (k := k) (H := H) (inst := Classical.decEq J) M j m x]
  congr!
end Coproducts

/-- **Indexed shifted coproduct evaluation (`Hom^gr(⨁ j, H^ext[-d j], G) ≃ₗ[k] ∀ j, G (d j)`).** -/
noncomputable def shiftedDirectSumNatExtHomEquiv (k : Type*) [CommRing k]
    (H : ℕ → Type u) [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)] [GSemiring H] [GAlgebra k H]
    (G : ℤ → Type v) [∀ m, AddCommGroup (G m)] [∀ m, Module k (G m)]
    [GradedSectionAction k H G] [IsUnitalGradedSectionAction k H G]
    {J : Type w} (d : J → ℤ) :
    GradedSectionHom k H (fun m : ℤ ↦ ⨁ j : J, GradedShift (GradedNatExt H) (d j) m) G ≃ₗ[k]
      ∀ j : J, G (d j) :=
  (GradedSectionHom.directSumLeftEquiv (fun j : J ↦ GradedShift (GradedNatExt H) (d j)) G).trans
    (LinearEquiv.piCongrRight fun j ↦ shiftedNatExtHomEquiv k H G (d j))

/-- Coordinate `j` of `shiftedDirectSumNatExtHomEquiv k H G d Φ`. -/
@[simp, grind =] theorem shiftedDirectSumNatExtHomEquiv_apply (k : Type*) [CommRing k]
    (H : ℕ → Type u) [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)] [GSemiring H] [GAlgebra k H]
    (G : ℤ → Type v) [∀ m, AddCommGroup (G m)] [∀ m, Module k (G m)]
    [GradedSectionAction k H G] [IsUnitalGradedSectionAction k H G]
    {J : Type w} [DecidableEq J] (d : J → ℤ)
    (Φ : GradedSectionHom k H (fun m : ℤ ↦ ⨁ j : J, GradedShift (GradedNatExt H) (d j) m) G)
    (j : J) :
    shiftedDirectSumNatExtHomEquiv k H G d Φ j =
      Φ.hom (d j) (DirectSum.lof k J (fun i ↦ GradedShift (GradedNatExt H) (d i) (d j)) j 1) := by
  simp [shiftedDirectSumNatExtHomEquiv]
end ShiftedEvaluationAndCoproducts
end DirectSum

namespace DirectSum
section TruncationAndSkyscraper
/-- Truncated graded family `M_{\ge m₀}` (`m ↦ PLift (m₀ ≤ m) → M m`). -/
abbrev GradedTruncGe (M : ℤ → Type u) (m₀ m : ℤ) : Type u := PLift (m₀ ≤ m) → M m

/-- Definitional unfolding of `GradedTruncGe M m₀ m`. -/
theorem GradedTruncGe_def (M : ℤ → Type u) (m₀ m : ℤ) :
    GradedTruncGe M m₀ m = (PLift (m₀ ≤ m) → M m) := rfl

section TruncGeAPI
variable {k : Type*} [CommRing k] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module k (H n)]
  {M : ℤ → Type u} [∀ m, AddCommGroup (M m)] [∀ m, Module k (M m)] [GradedSectionAction k H M]

/-- Canonical `GradedSectionAction` on `GradedTruncGe M m₀`. -/
instance instGradedSectionActionTruncGe (m₀ : ℤ) : GradedSectionAction k H (GradedTruncGe M m₀) :=
  ⟨fun n m ↦ let act := GradedSectionAction.hmul (k := k) (H := H) (M := M) n m
    LinearMap.mk₂ k (fun s f _ ↦ if hm : m₀ ≤ m then act s (f ⟨hm⟩) else 0)
      (fun _ _ _ ↦ funext fun _ ↦ by split_ifs with hm <;> simp [act, map_add])
      (fun _ _ _ ↦ funext fun _ ↦ by split_ifs with hm <;> simp [act, map_smul])
      (fun _ _ _ ↦ funext fun _ ↦ by split_ifs with hm <;> simp [act, map_add])
      (fun _ _ _ ↦ funext fun _ ↦ by split_ifs with hm <;> simp [act, map_smul])⟩

/-- Canonical graded inclusion `GradedTruncGe M m₀ → M`. -/
def truncGeInclusion (m₀ : ℤ) : GradedSectionHom k H (GradedTruncGe M m₀) M where
  hom m :=
    { toFun := fun f ↦ if hm : m₀ ≤ m then f ⟨hm⟩ else 0
      map_add' := fun _ _ ↦ by split_ifs <;> simp
      map_smul' := fun _ _ ↦ by split_ifs <;> simp }
  map_hmul n m s f := by
    change (if hnm : m₀ ≤ (n : ℤ) + m then
        (if hm : m₀ ≤ m then GradedSectionAction.hmul (k := k) (H := H) n m s (f ⟨hm⟩) else 0)
      else 0) =
      GradedSectionAction.hmul (k := k) (H := H) n m s (if hm : m₀ ≤ m then f ⟨hm⟩ else 0)
    by_cases hm : m₀ ≤ m
    · have hnm : m₀ ≤ (n : ℤ) + m := by omega
      simp [hm, hnm]
    · by_cases hnm : m₀ ≤ (n : ℤ) + m <;> simp [hm, hnm]

/-- Degree-`m` evaluation of `truncGeInclusion m₀`. -/
@[simp, grind =] theorem truncGeInclusion_hom_apply (m₀ m : ℤ) (f : GradedTruncGe M m₀ m) :
    (truncGeInclusion (k := k) (H := H) (M := M) m₀).hom m f =
      if hm : m₀ ≤ m then f ⟨hm⟩ else 0 := by rfl

/-- **Every truncation inclusion `truncGeInclusion m₀` is an asymptotic isomorphism.** -/
theorem isAsymptoticIso_truncGeInclusion (m₀ : ℤ) :
    (truncGeInclusion (k := k) (H := H) (M := M) m₀).IsAsymptoticIso :=
  ⟨m₀, fun m hm ↦ ⟨fun _ _ h ↦ funext fun ⟨_⟩ ↦ by simpa [truncGeInclusion, hm] using h,
    fun y ↦ ⟨fun _ ↦ y, by simp [truncGeInclusion, hm]⟩⟩⟩

/-- **Every truncation `GradedTruncGe M m₀` of an `S_+`-torsion-free family `M` is
`S_+`-torsion-free.** -/
theorem isIrrelevantTorsionFree_gradedTruncGe (m₀ : ℤ) (htf : IsIrrelevantTorsionFree k H M) :
    IsIrrelevantTorsionFree k H (GradedTruncGe M m₀) :=
  IsIrrelevantTorsionFree.of_injective (truncGeInclusion m₀)
    (fun _ _ _ h ↦ funext fun ⟨hm⟩ ↦ by simpa [truncGeInclusion, hm] using h) htf

/-- **Whenever `M (m₀ - 1)` is nontrivial, `truncGeInclusion m₀` fails `IsIrrelevantClosed`.** -/
theorem not_isIrrelevantClosed_truncGeInclusion (m₀ : ℤ) [Nontrivial (M (m₀ - 1))] :
    ¬ (truncGeInclusion (k := k) (H := H) (M := M) m₀).IsIrrelevantClosed := by
  intro hcl
  have hsurj := (isAsymptoticIso_truncGeInclusion (k := k) (H := H) (M := M) m₀)
    |>.surjective_hom_of_isIrrelevantClosed hcl (m₀ - 1)
  obtain ⟨y, hy⟩ := exists_ne (0 : M (m₀ - 1))
  obtain ⟨f, hf⟩ := hsurj y
  have hlt : ¬ m₀ ≤ m₀ - 1 := by omega
  simp [truncGeInclusion, hlt] at hf; exact hy hf.symm

/-- Whenever `M (m₀ - 1)` is nontrivial, `truncGeInclusion m₀` is not a saturated homomorphism. -/
theorem not_isSaturatedHom_truncGeInclusion (m₀ : ℤ) [Nontrivial (M (m₀ - 1))] :
    ¬ (truncGeInclusion (k := k) (H := H) (M := M) m₀).IsSaturatedHom :=
  fun hsat ↦ not_isIrrelevantClosed_truncGeInclusion m₀ hsat.2.1
end TruncGeAPI

/-- Constant `ℕ`-graded family `n ↦ k` modeling the polynomial section ring `k[T]` (`k T^n ≅ k`). -/
abbrev ConstGrade (k : Type u) : ℕ → Type u := fun _ ↦ k

/-- Degree-`0` skyscraper graded module family over `k[T]` (`PLift (m = 0) → k`). -/
abbrev SkyscraperZero (k : Type u) (m : ℤ) : Type u := PLift (m = 0) → k

/-- Graded section action of `ConstGrade k` (`k[T]`) on `SkyscraperZero k`: degree `0` acts by
scalar multiplication and all positive degrees `n ≥ 1` act by `0`. -/
instance instGradedSectionActionSkyscraperZero {k : Type u} [CommRing k] :
    GradedSectionAction k (ConstGrade k) (SkyscraperZero k) where
  hmul n m := match n with
    | 0 => LinearMap.mk₂ k (fun s f h0 ↦ s * f ⟨by have h := h0.down; omega⟩)
        (fun s₁ s₂ _ ↦ funext fun _ ↦ add_mul s₁ s₂ _) (fun r s _ ↦ funext fun _ ↦ mul_assoc r s _)
        (fun s _ _ ↦ funext fun _ ↦ mul_add s _ _) (fun r s _ ↦ funext fun _ ↦ mul_left_comm s r _)
    | _ + 1 => 0

/-- Over any nontrivial commutative ring `k`, `SkyscraperZero k 0` is nontrivial. -/
scoped instance instNontrivialSkyscraperZero {k : Type u} [CommRing k] [Nontrivial k] :
    Nontrivial (SkyscraperZero k 0) :=
  ⟨⟨fun _ ↦ 1, 0, fun h ↦ one_ne_zero (congrFun h ⟨rfl⟩)⟩⟩

/-- **Over any nontrivial commutative ring `k`, `SkyscraperZero k` fails
`IsIrrelevantTorsionFree`.** -/
theorem not_isIrrelevantTorsionFree_skyscraperZero (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ IsIrrelevantTorsionFree k (ConstGrade k) (SkyscraperZero k) := by
  intro htf; let e0 : SkyscraperZero k 0 := fun _ ↦ 1
  have he0 : e0 = 0 := htf 0 e0 1 Nat.one_pos fun n hn s ↦ by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    change ((0 : ConstGrade k (l + 1) →ₗ[k] SkyscraperZero k 0 →ₗ[k]
      SkyscraperZero k (((l + 1 : ℕ) : ℤ) + 0)) s) e0 = 0
    simp
  exact one_ne_zero (congrFun he0 ⟨rfl⟩)
end TruncationAndSkyscraper
end DirectSum

end
