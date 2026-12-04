module

public import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.EulerSplicedAbelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Module

/-!
# Symmetric Monoidal Structure and `Ext` on Euler-Spliced Categories

This module constructs the symmetric monoidal tensor product `X ⊗ Y` with unit `S⁰` on
`EulerSplicedModule R S`, establishes `MonoidalCategory`, `BraidedCategory`, and
`SymmetricCategory` instances, and equips `EulerSplicedModule R S` with `HasExt`.

All objects and morphisms are ungraded (matching ungraded commutative `ℚ`-algebras `R`), and all
results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSplicedTensorObj`: tensor product `X ⊗ Y`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.tensorSplicingMap`: tensor-product splicing
  map.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSplicedTensorHom`: tensor product of
  morphisms.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSplicedIsoOfEquiv`: componentwise
  isomorphisms.

## Main results

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSplicedSymmetric`: `SymmetricCategory`
  instance.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.instHasExtEulerSplicedModule`: `HasExt`
  instance.

## References

- J. P. C. Greenlees, *Rational `S¹`-equivariant stable homotopy theory*, Mem. Amer. Math. Soc.
  138 (1999), no. 661.
-/

namespace PaperLib.AlgebraicTopology.GreenleesRationalTorus

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

public section

/-! ### Symmetric Monoidal Structure and `Ext` on `EulerSplicedModule R S` -/

private theorem eulerSpliced_isLocalizedModule {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} (X : EulerSplicedModule R S) : IsLocalizedModule S X.splicing := by
  refine IsLocalizedModule.mk (fun s ↦ ?_) (fun y ↦ ?_) (fun {x₁ x₂} h ↦ ?_)
  · let u := (IsLocalization.map_units (Localization S) s).unit
    have hu₁ : algebraMap R (Localization S) s.1 * u.inv = 1 := u.val_inv
    have hu₂ : u.inv * algebraMap R (Localization S) s.1 = 1 := u.inv_val
    refine ⟨⟨algebraMap R _ s.1,
      { toFun := fun z ↦ u.inv • z, map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun r z ↦ by
          simp only [RingHom.id_apply]
          rw [← algebraMap_smul (Localization S) r z, smul_smul, mul_comm u.inv, ← smul_smul,
            algebraMap_smul] },
      LinearMap.ext fun z ↦ by
        change s.1 • (u.inv • z) = z
        rw [← algebraMap_smul (Localization S) s.1, smul_smul, hu₁, one_smul],
      LinearMap.ext fun z ↦ by
        change u.inv • (s.1 • z) = z
        rw [← algebraMap_smul (Localization S) s.1, smul_smul, hu₂, one_smul]⟩, rfl⟩
  · obtain ⟨s, hs, x, hx⟩ := X.coker_torsion y; exact ⟨⟨x, ⟨s, hs⟩⟩, hx.symm⟩
  · obtain ⟨s, hs, hxs⟩ := X.ker_torsion (x₁ - x₂) (by rw [map_sub, h, sub_self])
    exact ⟨⟨s, hs⟩, sub_eq_zero.mp (by rwa [smul_sub] at hxs)⟩

/-- Canonical `S⁻¹ R`-linear equivalence identifying `(S⁻¹ R ⊗_ℚ V₁) ⊗_{S⁻¹ R} (S⁻¹ R ⊗_ℚ V₂)`
with `S⁻¹ R ⊗_ℚ (V₁ ⊗_ℚ V₂)`. -/
noncomputable def eulerSplicedLocMulEquiv {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} (V₁ V₂ : Type u) [AddCommGroup V₁] [Module ℚ V₁]
    [AddCommGroup V₂] [Module ℚ V₂] :
    ((Localization S ⊗[ℚ] V₁) ⊗[Localization S] (Localization S ⊗[ℚ] V₂)) ≃ₗ[Localization S]
      (Localization S ⊗[ℚ] (V₁ ⊗[ℚ] V₂)) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ (Localization S) (Localization S)
      (Localization S ⊗[ℚ] V₁) V₂).trans
    (TensorProduct.AlgebraTensorModule.assoc ℚ ℚ (Localization S) (Localization S) V₁ V₂)

@[simp] theorem eulerSplicedLocMulEquiv_tmul {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {V₁ V₂ : Type u} [AddCommGroup V₁] [Module ℚ V₁]
    [AddCommGroup V₂] [Module ℚ V₂] (t₁ t₂ : Localization S) (v₁ : V₁) (v₂ : V₂) :
    eulerSplicedLocMulEquiv V₁ V₂ ((t₁ ⊗ₜ[ℚ] v₁) ⊗ₜ[Localization S] (t₂ ⊗ₜ[ℚ] v₂)) =
      (t₁ * t₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) := by
  change TensorProduct.AlgebraTensorModule.assoc ℚ ℚ (Localization S) (Localization S) V₁ V₂
      ((t₂ • (t₁ ⊗ₜ[ℚ] v₁)) ⊗ₜ[ℚ] v₂) = _
  rw [show t₂ • (t₁ ⊗ₜ[ℚ] v₁) = (t₂ * t₁) ⊗ₜ[ℚ] v₁ from rfl, mul_comm]; rfl

private noncomputable def locMulBilin {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    (V₁ V₂ : Type u) [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂] :
    (Localization S ⊗[ℚ] V₁) →ₗ[ℚ] (Localization S ⊗[ℚ] V₂) →ₗ[ℚ]
      (Localization S ⊗[ℚ] (V₁ ⊗[ℚ] V₂)) :=
  LinearMap.mk₂ ℚ (fun a b ↦ eulerSplicedLocMulEquiv V₁ V₂ (a ⊗ₜ[Localization S] b))
    (fun _ _ _ ↦ by rw [TensorProduct.add_tmul, map_add])
    (fun q a b ↦ by
      rw [← algebraMap_smul (Localization S) q a, ← TensorProduct.smul_tmul', map_smul,
        algebraMap_smul])
    (fun _ _ _ ↦ by rw [TensorProduct.tmul_add, map_add])
    (fun q a b ↦ by
      rw [← algebraMap_smul (Localization S) q b, TensorProduct.tmul_smul, map_smul,
        algebraMap_smul])

private theorem locMulBilin_tmul {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {V₁ V₂ : Type u} [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
    (t₁ t₂ : Localization S) (v₁ : V₁) (v₂ : V₂) :
    locMulBilin V₁ V₂ (t₁ ⊗ₜ[ℚ] v₁) (t₂ ⊗ₜ[ℚ] v₂) = (t₁ * t₂) ⊗ₜ[ℚ] (v₁ ⊗ₜ[ℚ] v₂) :=
  eulerSplicedLocMulEquiv_tmul t₁ t₂ v₁ v₂

/-- Tensor-product splicing map `X.N ⊗_R Y.N →ₗ[R] S⁻¹ R ⊗_ℚ (X.V ⊗_ℚ Y.V)`. -/
noncomputable def tensorSplicingMap {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} (X Y : EulerSplicedModule R S) :
    (X.borelMod ⊗[R] Y.borelMod) →ₗ[R]
      (Localization S ⊗[ℚ] (X.geomFixed ⊗[ℚ] Y.geomFixed)) :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun x y ↦ eulerSplicedLocMulEquiv X.geomFixed Y.geomFixed
      (X.splicing x ⊗ₜ[Localization S] Y.splicing y))
    (fun _ _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun r x y ↦ by
      simp only [map_smul]
      rw [← algebraMap_smul (Localization S) r (X.splicing x), ← TensorProduct.smul_tmul',
        map_smul, algebraMap_smul])
    (fun _ _ _ ↦ by simp [TensorProduct.tmul_add])
    (fun r x y ↦ by
      simp only [map_smul]
      rw [← algebraMap_smul (Localization S) r (Y.splicing y), TensorProduct.tmul_smul,
        map_smul, algebraMap_smul]))

/-- Evaluation of `tensorSplicingMap` on elementary tensors. -/
@[simp] theorem tensorSplicingMap_tmul {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    (X Y : EulerSplicedModule R S) (x : X.borelMod) (y : Y.borelMod) :
    tensorSplicingMap X Y (x ⊗ₜ[R] y) =
      eulerSplicedLocMulEquiv X.geomFixed Y.geomFixed
        (X.splicing x ⊗ₜ[Localization S] Y.splicing y) := by
  simp [tensorSplicingMap]

/-- Symmetric monoidal tensor product `(X.N ⊗_R Y.N, X.V ⊗_ℚ Y.V, β_X ⊗ β_Y)` in
`EulerSplicedModule R S`. -/
@[expose] noncomputable def eulerSplicedTensorObj {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} (X Y : EulerSplicedModule R S) : EulerSplicedModule R S where
  borelMod := X.borelMod ⊗[R] Y.borelMod
  geomFixed := X.geomFixed ⊗[ℚ] Y.geomFixed
  splicing := tensorSplicingMap X Y
  ker_torsion := fun z hz ↦ by
    have : IsLocalizedModule S X.splicing := eulerSpliced_isLocalizedModule X
    have : IsLocalizedModule S Y.splicing := eulerSpliced_isLocalizedModule Y
    have hX := IsLocalizedModule.isBaseChange S (Localization S) X.splicing
    have hY := IsLocalizedModule.isBaseChange S (Localization S) Y.splicing
    let bc : (Localization S ⊗[R] (X.borelMod ⊗[R] Y.borelMod)) ≃ₗ[Localization S]
        ((Localization S ⊗[R] X.borelMod) ⊗[Localization S]
          (Localization S ⊗[R] Y.borelMod)) :=
      (TensorProduct.AlgebraTensorModule.assoc R R (Localization S) (Localization S)
          X.borelMod Y.borelMod).symm.trans
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R (Localization S) (Localization S)
          (Localization S ⊗[R] X.borelMod) Y.borelMod).symm
    let eAll := bc.trans ((TensorProduct.congr hX.equiv hY.equiv).trans
      (eulerSplicedLocMulEquiv X.geomFixed Y.geomFixed))
    have heAll : ∀ w, eAll ((1 : Localization S) ⊗ₜ[R] w) = tensorSplicingMap X Y w := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | tmul x y =>
        rw [tensorSplicingMap_tmul]
        change eulerSplicedLocMulEquiv X.geomFixed Y.geomFixed
          (hX.equiv ((1 : Localization S) ⊗ₜ[R] x) ⊗ₜ[Localization S]
            hY.equiv ((1 : Localization S) ⊗ₜ[R] y)) = _
        simp [hX.equiv_tmul, hY.equiv_tmul]
      | add _ _ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
    have hzero : (1 : Localization S) ⊗ₜ[R] z = 0 :=
      eAll.injective (by rw [heAll, hz, map_zero])
    have : IsLocalizedModule S (TensorProduct.mk R (Localization S)
        (X.borelMod ⊗[R] Y.borelMod) 1) :=
      IsLocalization.tensorProduct_isLocalizedModule S (Localization S)
    obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := S)
      (f := TensorProduct.mk R (Localization S) (X.borelMod ⊗[R] Y.borelMod) 1)
      (x₁ := z) (x₂ := 0) (by simpa using hzero)
    exact ⟨s.1, s.2, by simpa [Submonoid.smul_def] using hs⟩
  coker_torsion := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul t uv =>
      induction uv using TensorProduct.inductionOn with
      | tmul u v =>
        obtain ⟨s₁, hs₁, x, hx⟩ := X.coker_torsion (t ⊗ₜ[ℚ] u)
        obtain ⟨s₂, hs₂, y, hy⟩ := Y.coker_torsion ((1 : Localization S) ⊗ₜ[ℚ] v)
        refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, x ⊗ₜ[R] y, ?_⟩
        rw [tensorSplicingMap_tmul, hx, hy, ← algebraMap_smul (Localization S) s₁,
          ← algebraMap_smul (Localization S) s₂, TensorProduct.tmul_smul, map_smul,
          ← TensorProduct.smul_tmul', map_smul, eulerSplicedLocMulEquiv_tmul, mul_one,
          smul_smul, ← map_mul, algebraMap_smul, mul_comm s₂ s₁]
      | add _ _ h₁ h₂ =>
        obtain ⟨s₁, hs₁, z₁, hz₁⟩ := h₁; obtain ⟨s₂, hs₂, z₂, hz₂⟩ := h₂
        refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, s₂ • z₁ + s₁ • z₂, ?_⟩
        rw [map_add, map_smul, map_smul, hz₁, hz₂, smul_smul, smul_smul, mul_comm s₂ s₁,
          ← smul_add, TensorProduct.tmul_add]
    | add _ _ h₁ h₂ =>
      obtain ⟨s₁, hs₁, z₁, hz₁⟩ := h₁; obtain ⟨s₂, hs₂, z₂, hz₂⟩ := h₂
      refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, s₂ • z₁ + s₁ • z₂, ?_⟩
      rw [map_add, map_smul, map_smul, hz₁, hz₂, smul_smul, smul_smul, mul_comm s₂ s₁, ← smul_add]

@[simp] theorem eulerSplicedTensorObj_splicing {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} (X Y : EulerSplicedModule R S) :
    (eulerSplicedTensorObj X Y).splicing = tensorSplicingMap X Y := rfl

private theorem locMulBilin_lTensor_map {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {V₁ W₁ V₂ W₂ : Type u} [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup W₁] [Module ℚ W₁]
    [AddCommGroup V₂] [Module ℚ V₂] [AddCommGroup W₂] [Module ℚ W₂]
    (g₁ : V₁ →ₗ[ℚ] W₁) (g₂ : V₂ →ₗ[ℚ] W₂)
    (a : Localization S ⊗[ℚ] V₁) (b : Localization S ⊗[ℚ] V₂) :
    locMulBilin W₁ W₂ (LinearMap.lTensor (Localization S) g₁ a)
        (LinearMap.lTensor (Localization S) g₂ b) =
      LinearMap.lTensor (Localization S) (TensorProduct.map g₁ g₂) (locMulBilin V₁ V₂ a b) := by
  induction a using TensorProduct.inductionOn with
  | tmul t₁ v₁ =>
    induction b using TensorProduct.inductionOn with
    | tmul t₂ v₂ =>
      change locMulBilin W₁ W₂ (t₁ ⊗ₜ[ℚ] g₁ v₁) (t₂ ⊗ₜ[ℚ] g₂ v₂) =
        LinearMap.lTensor (Localization S) (TensorProduct.map g₁ g₂)
          (locMulBilin V₁ V₂ (t₁ ⊗ₜ[ℚ] v₁) (t₂ ⊗ₜ[ℚ] v₂))
      rw [locMulBilin_tmul, locMulBilin_tmul]; rfl
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

private theorem locMulBilin_comm {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {V₁ V₂ : Type u} [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
    (a : Localization S ⊗[ℚ] V₁) (b : Localization S ⊗[ℚ] V₂) :
    locMulBilin V₂ V₁ b a =
      LinearMap.lTensor (Localization S) (TensorProduct.comm ℚ V₁ V₂).toLinearMap
        (locMulBilin V₁ V₂ a b) := by
  induction a using TensorProduct.inductionOn with
  | tmul t₁ v₁ =>
    induction b using TensorProduct.inductionOn with
    | tmul t₂ v₂ => rw [locMulBilin_tmul, locMulBilin_tmul, mul_comm]; rfl
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

private theorem locMulBilin_assoc {R : Type u} [CommRing R] [Algebra ℚ R] {S : Submonoid R}
    {V₁ V₂ V₃ : Type u} [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
    [AddCommGroup V₃] [Module ℚ V₃]
    (a : Localization S ⊗[ℚ] V₁) (b : Localization S ⊗[ℚ] V₂) (c : Localization S ⊗[ℚ] V₃) :
    locMulBilin V₁ (V₂ ⊗[ℚ] V₃) a (locMulBilin V₂ V₃ b c) =
      LinearMap.lTensor (Localization S) (TensorProduct.assoc ℚ V₁ V₂ V₃).toLinearMap
        (locMulBilin (V₁ ⊗[ℚ] V₂) V₃ (locMulBilin V₁ V₂ a b) c) := by
  induction a using TensorProduct.inductionOn with
  | tmul t₁ v₁ =>
    induction b using TensorProduct.inductionOn with
    | tmul t₂ v₂ =>
      induction c using TensorProduct.inductionOn with
      | tmul t₃ v₃ =>
        rw [locMulBilin_tmul, locMulBilin_tmul, locMulBilin_tmul, locMulBilin_tmul, mul_assoc]; rfl
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]

/-- Tensor product of morphisms in `EulerSplicedModule R S`. -/
@[expose] noncomputable def eulerSplicedTensorHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X₁ Y₁ X₂ Y₂ : EulerSplicedModule R S} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    eulerSplicedTensorObj X₁ X₂ ⟶ eulerSplicedTensorObj Y₁ Y₂ where
  borelHom := TensorProduct.map f₁.borelHom f₂.borelHom
  geomHom := TensorProduct.map f₁.geomHom f₂.geomHom
  comm z := by
    refine eulerSpliced_comm_eq_comp (X := eulerSplicedTensorObj X₁ X₂)
      (Y := eulerSplicedTensorObj Y₁ Y₂)
      (TensorProduct.map f₁.borelHom f₂.borelHom) (TensorProduct.map f₁.geomHom f₂.geomHom)
      (TensorProduct.ext' fun x₁ x₂ ↦ ?_) z
    change tensorSplicingMap Y₁ Y₂ (f₁.borelHom x₁ ⊗ₜ[R] f₂.borelHom x₂) =
      LinearMap.lTensor (Localization S) (TensorProduct.map f₁.geomHom f₂.geomHom)
        (tensorSplicingMap X₁ X₂ (x₁ ⊗ₜ[R] x₂))
    rw [tensorSplicingMap_tmul, tensorSplicingMap_tmul, f₁.comm, f₂.comm]
    exact locMulBilin_lTensor_map f₁.geomHom f₂.geomHom _ _

@[simp] theorem eulerSplicedTensorHom_borelHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X₁ Y₁ X₂ Y₂ : EulerSplicedModule R S} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    (eulerSplicedTensorHom f₁ f₂).borelHom = TensorProduct.map f₁.borelHom f₂.borelHom := rfl

@[simp] theorem eulerSplicedTensorHom_geomHom {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X₁ Y₁ X₂ Y₂ : EulerSplicedModule R S} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    (eulerSplicedTensorHom f₁ f₂).geomHom = TensorProduct.map f₁.geomHom f₂.geomHom := rfl

/-- Construct an isomorphism in `EulerSplicedModule R S` from compatible linear equivalences. -/
@[expose] noncomputable def eulerSplicedIsoOfEquiv {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} {X Y : EulerSplicedModule R S}
    (eb : X.borelMod ≃ₗ[R] Y.borelMod) (eg : X.geomFixed ≃ₗ[ℚ] Y.geomFixed)
    (hcomm : ∀ x, Y.splicing (eb x) = LinearMap.lTensor (Localization S) eg.toLinearMap
      (X.splicing x)) : X ≅ Y :=
  { hom := { borelHom := eb.toLinearMap, geomHom := eg.toLinearMap, comm := hcomm }
    inv :=
      { borelHom := eb.symm.toLinearMap, geomHom := eg.symm.toLinearMap
        comm := fun y ↦ by
          have h1 := hcomm (eb.symm y); rw [eb.apply_symm_apply] at h1
          change X.splicing (eb.symm y) =
            LinearMap.lTensor (Localization S) eg.symm.toLinearMap (Y.splicing y)
          rw [h1, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
            show eg.symm.toLinearMap.comp eg.toLinearMap = LinearMap.id from
              LinearMap.ext fun v ↦ eg.symm_apply_apply v, LinearMap.lTensor_id,
            LinearMap.id_apply] }
    hom_inv_id := eulerSplicedHom_ext (LinearMap.ext fun x ↦ eb.symm_apply_apply x)
      (LinearMap.ext fun x ↦ eg.symm_apply_apply x)
    inv_hom_id := eulerSplicedHom_ext (LinearMap.ext fun y ↦ eb.apply_symm_apply y)
      (LinearMap.ext fun y ↦ eg.apply_symm_apply y) }

/-- Monoidal category structure data on `EulerSplicedModule R S`. -/
noncomputable instance instMonoidalCategoryStructEulerSplicedModule {R : Type u}
    [CommRing R] [Algebra ℚ R] {S : Submonoid R} :
    MonoidalCategoryStruct (EulerSplicedModule R S) where
  tensorObj := eulerSplicedTensorObj
  whiskerLeft X _ _ f := eulerSplicedTensorHom (𝟙 X) f
  whiskerRight f Y := eulerSplicedTensorHom f (𝟙 Y)
  tensorHom := eulerSplicedTensorHom
  tensorUnit := eulerSplicedSphere R S
  associator X Y Z := eulerSplicedIsoOfEquiv
    (X := eulerSplicedTensorObj (eulerSplicedTensorObj X Y) Z)
    (Y := eulerSplicedTensorObj X (eulerSplicedTensorObj Y Z))
    (TensorProduct.assoc R X.borelMod Y.borelMod Z.borelMod)
    (TensorProduct.assoc ℚ X.geomFixed Y.geomFixed Z.geomFixed)
    (fun w ↦ by
      refine eulerSpliced_comm_eq_comp
        (X := eulerSplicedTensorObj (eulerSplicedTensorObj X Y) Z)
        (Y := eulerSplicedTensorObj X (eulerSplicedTensorObj Y Z))
        (TensorProduct.assoc R X.borelMod Y.borelMod Z.borelMod).toLinearMap
        (TensorProduct.assoc ℚ X.geomFixed Y.geomFixed Z.geomFixed).toLinearMap
        (TensorProduct.ext_threefold fun x y z ↦ ?_) w
      let yz : (eulerSplicedTensorObj Y Z).borelMod := y ⊗ₜ[R] z
      let xy : (eulerSplicedTensorObj X Y).borelMod := x ⊗ₜ[R] y
      have hL : (eulerSplicedTensorObj X (eulerSplicedTensorObj Y Z)).splicing (x ⊗ₜ[R] yz) =
          locMulBilin X.geomFixed (Y.geomFixed ⊗[ℚ] Z.geomFixed) (X.splicing x)
            (locMulBilin Y.geomFixed Z.geomFixed (Y.splicing y) (Z.splicing z)) := by
        have h1 := tensorSplicingMap_tmul X (eulerSplicedTensorObj Y Z) x yz
        have h2 := tensorSplicingMap_tmul Y Z y z
        refine h1.trans (by
          dsimp only [eulerSplicedTensorObj]
          change locMulBilin X.geomFixed (Y.geomFixed ⊗[ℚ] Z.geomFixed) (X.splicing x)
              (tensorSplicingMap Y Z (y ⊗ₜ[R] z)) = _
          rw [h2]; rfl)
      have hR : (eulerSplicedTensorObj (eulerSplicedTensorObj X Y) Z).splicing (xy ⊗ₜ[R] z) =
          locMulBilin (X.geomFixed ⊗[ℚ] Y.geomFixed) Z.geomFixed
            (locMulBilin X.geomFixed Y.geomFixed (X.splicing x) (Y.splicing y)) (Z.splicing z) := by
        have h1 := tensorSplicingMap_tmul (eulerSplicedTensorObj X Y) Z xy z
        have h2 := tensorSplicingMap_tmul X Y x y
        refine h1.trans (by
          dsimp only [eulerSplicedTensorObj]
          change locMulBilin (X.geomFixed ⊗[ℚ] Y.geomFixed) Z.geomFixed
              (tensorSplicingMap X Y (x ⊗ₜ[R] y)) (Z.splicing z) = _
          rw [h2]; rfl)
      have hMain : (eulerSplicedTensorObj X (eulerSplicedTensorObj Y Z)).splicing (x ⊗ₜ[R] yz) =
          LinearMap.lTensor (Localization S)
            (TensorProduct.assoc ℚ X.geomFixed Y.geomFixed Z.geomFixed).toLinearMap
            ((eulerSplicedTensorObj (eulerSplicedTensorObj X Y) Z).splicing (xy ⊗ₜ[R] z)) := by
        rw [hL, hR]
        exact locMulBilin_assoc (X.splicing x) (Y.splicing y) (Z.splicing z)
      exact hMain)
  leftUnitor X := eulerSplicedIsoOfEquiv
    (X := eulerSplicedTensorObj (eulerSplicedSphere R S) X) (Y := X)
    (TensorProduct.lid R X.borelMod)
    ((TensorProduct.congr (ULift.moduleEquiv (R := ℚ) (M := ℚ))
      (LinearEquiv.refl ℚ X.geomFixed)).trans (TensorProduct.lid ℚ X.geomFixed))
    (fun w ↦ by
      refine eulerSpliced_comm_eq_comp (X := eulerSplicedTensorObj (eulerSplicedSphere R S) X)
        (Y := X)
        (TensorProduct.lid R X.borelMod).toLinearMap _ (TensorProduct.ext' fun (r : R) x ↦ ?_) w
      have h1 : LinearMap.lTensor (Localization S)
          (((TensorProduct.congr (ULift.moduleEquiv (R := ℚ) (M := ℚ))
            (LinearEquiv.refl ℚ X.geomFixed)).trans
            (TensorProduct.lid ℚ X.geomFixed)).toLinearMap)
          ((eulerSplicedTensorObj (eulerSplicedSphere R S) X).splicing
            ((r : (eulerSplicedSphere R S).borelMod) ⊗ₜ[R] x)) =
          LinearMap.lTensor (Localization S)
            (((TensorProduct.congr (ULift.moduleEquiv (R := ℚ) (M := ℚ))
              (LinearEquiv.refl ℚ X.geomFixed)).trans
              (TensorProduct.lid ℚ X.geomFixed)).toLinearMap)
            (locMulBilin (ULift.{u} ℚ) X.geomFixed
              (algebraMap R (Localization S) r ⊗ₜ[ℚ] ULift.up (1 : ℚ)) (X.splicing x)) :=
        congrArg _ (tensorSplicingMap_tmul (eulerSplicedSphere R S) X r x)
      have hlhs : (X.splicing.comp (TensorProduct.lid R X.borelMod).toLinearMap)
          ((r : (eulerSplicedSphere R S).borelMod) ⊗ₜ[R] x) = X.splicing (r • x) := rfl
      refine hlhs.trans (Eq.trans ?_ h1.symm)
      rw [map_smul]
      induction X.splicing x using TensorProduct.inductionOn with
      | tmul t v =>
        rw [locMulBilin_tmul, ← algebraMap_smul (Localization S) r,
          TensorProduct.smul_tmul', LinearMap.lTensor_tmul]
        simp [mul_comm]
      | add _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂])
  rightUnitor X := eulerSplicedIsoOfEquiv
    (X := eulerSplicedTensorObj X (eulerSplicedSphere R S)) (Y := X)
    (TensorProduct.rid R X.borelMod)
    ((TensorProduct.congr (LinearEquiv.refl ℚ X.geomFixed)
      (ULift.moduleEquiv (R := ℚ) (M := ℚ))).trans (TensorProduct.rid ℚ X.geomFixed))
    (fun w ↦ by
      refine eulerSpliced_comm_eq_comp (X := eulerSplicedTensorObj X (eulerSplicedSphere R S))
        (Y := X)
        (TensorProduct.rid R X.borelMod).toLinearMap _ (TensorProduct.ext' fun x (r : R) ↦ ?_) w
      have h1 : LinearMap.lTensor (Localization S)
          (((TensorProduct.congr (LinearEquiv.refl ℚ X.geomFixed)
            (ULift.moduleEquiv (R := ℚ) (M := ℚ))).trans
            (TensorProduct.rid ℚ X.geomFixed)).toLinearMap)
          ((eulerSplicedTensorObj X (eulerSplicedSphere R S)).splicing
            (x ⊗ₜ[R] (r : (eulerSplicedSphere R S).borelMod))) =
          LinearMap.lTensor (Localization S)
            (((TensorProduct.congr (LinearEquiv.refl ℚ X.geomFixed)
              (ULift.moduleEquiv (R := ℚ) (M := ℚ))).trans
              (TensorProduct.rid ℚ X.geomFixed)).toLinearMap)
            (locMulBilin X.geomFixed (ULift.{u} ℚ) (X.splicing x)
              (algebraMap R (Localization S) r ⊗ₜ[ℚ] ULift.up (1 : ℚ))) :=
        congrArg _ (tensorSplicingMap_tmul X (eulerSplicedSphere R S) x r)
      have hlhs : (X.splicing.comp (TensorProduct.rid R X.borelMod).toLinearMap)
          (x ⊗ₜ[R] (r : (eulerSplicedSphere R S).borelMod)) = X.splicing (r • x) := rfl
      refine hlhs.trans (Eq.trans ?_ h1.symm)
      rw [map_smul]
      induction X.splicing x using TensorProduct.inductionOn with
      | tmul t v =>
        rw [locMulBilin_tmul, ← algebraMap_smul (Localization S) r,
          TensorProduct.smul_tmul', LinearMap.lTensor_tmul]
        simp [mul_comm]
      | add _ _ h₁ h₂ => simp only [smul_add, map_add, LinearMap.add_apply, h₁, h₂])

private theorem tensor_ext4 {A : Type v} [CommRing A] {M₁ M₂ M₃ M₄ N : Type u}
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃] [AddCommGroup M₄] [Module A M₄]
    [AddCommGroup N] [Module A N]
    {f g : (((M₁ ⊗[A] M₂) ⊗[A] M₃) ⊗[A] M₄) →ₗ[A] N}
    (h : ∀ m₁ m₂ m₃ m₄, f (((m₁ ⊗ₜ[A] m₂) ⊗ₜ[A] m₃) ⊗ₜ[A] m₄) =
      g (((m₁ ⊗ₜ[A] m₂) ⊗ₜ[A] m₃) ⊗ₜ[A] m₄)) : f = g := by
  refine TensorProduct.ext' fun m123 m₄ ↦ ?_
  induction m123 using TensorProduct.inductionOn with
  | tmul m12 m₃ =>
    induction m12 using TensorProduct.inductionOn with
    | tmul m₁ m₂ => exact h m₁ m₂ m₃ m₄
    | add a b ha hb =>
      rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, ha, hb]
  | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]

private theorem tensor_ext_right3 {A : Type v} [CommRing A] {M₁ M₂ M₃ N : Type u}
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    [AddCommGroup M₃] [Module A M₃] [AddCommGroup N] [Module A N]
    {f g : (M₁ ⊗[A] (M₂ ⊗[A] M₃)) →ₗ[A] N}
    (h : ∀ m₁ m₂ m₃, f (m₁ ⊗ₜ[A] (m₂ ⊗ₜ[A] m₃)) = g (m₁ ⊗ₜ[A] (m₂ ⊗ₜ[A] m₃))) : f = g := by
  refine TensorProduct.ext' fun m₁ m23 ↦ ?_
  induction m23 using TensorProduct.inductionOn with
  | tmul m₂ m₃ => exact h m₁ m₂ m₃
  | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]

/-- `EulerSplicedModule R S` is a monoidal category with unit `S⁰ = eulerSplicedSphere R S`. -/
noncomputable instance eulerSplicedMonoidal {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} : MonoidalCategory (EulerSplicedModule R S) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ ↦ by
      exact eulerSplicedHom_ext
        (TensorProduct.ext' fun _ _ ↦ rfl) (TensorProduct.ext' fun _ _ ↦ rfl))
    (id_tensorHom := fun _ {_ _} _ ↦ rfl)
    (tensorHom_id := fun {_ _} _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ ↦ by
      exact eulerSplicedHom_ext
        (TensorProduct.ext' fun _ _ ↦ rfl) (TensorProduct.ext' fun _ _ ↦ rfl))
    (associator_naturality := fun _ _ _ ↦ by
      exact eulerSplicedHom_ext
        (TensorProduct.ext_threefold fun _ _ _ ↦ rfl) (TensorProduct.ext_threefold fun _ _ _ ↦ rfl))
    (leftUnitor_naturality := fun f ↦ by
      exact eulerSplicedHom_ext
        (TensorProduct.ext' fun (r : R) x ↦ (map_smul f.borelHom r x).symm)
        (TensorProduct.ext' fun (q : ULift.{u} ℚ) v ↦ by
          change q.down • f.geomHom v = f.geomHom (q.down • v)
          exact (map_smul f.geomHom q.down v).symm))
    (rightUnitor_naturality := fun f ↦ by
      exact eulerSplicedHom_ext
        (TensorProduct.ext' fun x (r : R) ↦ (map_smul f.borelHom r x).symm)
        (TensorProduct.ext' fun v (q : ULift.{u} ℚ) ↦ by
          change q.down • f.geomHom v = f.geomHom (q.down • v)
          exact (map_smul f.geomHom q.down v).symm))
    (pentagon := fun _ _ _ _ ↦ by
      exact eulerSplicedHom_ext (tensor_ext4 fun _ _ _ _ ↦ rfl) (tensor_ext4 fun _ _ _ _ ↦ rfl))
    (triangle := fun _ _ ↦ by
      exact eulerSplicedHom_ext
        (TensorProduct.ext_threefold fun x (r : R) y ↦ (TensorProduct.smul_tmul r x y).symm)
        (TensorProduct.ext_threefold fun x (q : ULift.{u} ℚ) y ↦ by
          change x ⊗ₜ[ℚ] (q.down • y) = (q.down • x) ⊗ₜ[ℚ] y
          exact (TensorProduct.smul_tmul q.down x y).symm))

/-- `EulerSplicedModule R S` is a braided monoidal category. -/
noncomputable instance eulerSplicedBraided {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} : BraidedCategory (EulerSplicedModule R S) where
  braiding X Y := eulerSplicedIsoOfEquiv (X := eulerSplicedTensorObj X Y)
    (Y := eulerSplicedTensorObj Y X)
    (TensorProduct.comm R X.borelMod Y.borelMod) (TensorProduct.comm ℚ X.geomFixed Y.geomFixed)
    (fun w ↦ by
      refine eulerSpliced_comm_eq_comp (X := eulerSplicedTensorObj X Y)
        (Y := eulerSplicedTensorObj Y X)
        (TensorProduct.comm R X.borelMod Y.borelMod).toLinearMap
        (TensorProduct.comm ℚ X.geomFixed Y.geomFixed).toLinearMap
        (TensorProduct.ext' fun x y ↦ ?_) w
      change tensorSplicingMap Y X (y ⊗ₜ[R] x) =
        LinearMap.lTensor (Localization S) (TensorProduct.comm ℚ _ _).toLinearMap
          (tensorSplicingMap X Y (x ⊗ₜ[R] y))
      rw [tensorSplicingMap_tmul, tensorSplicingMap_tmul]
      exact locMulBilin_comm (X.splicing x) (Y.splicing y))
  braiding_naturality_right _ _ _ _ := by
    exact eulerSplicedHom_ext (TensorProduct.ext' fun _ _ ↦ rfl) (TensorProduct.ext' fun _ _ ↦ rfl)
  braiding_naturality_left _ _ := by
    exact eulerSplicedHom_ext (TensorProduct.ext' fun _ _ ↦ rfl) (TensorProduct.ext' fun _ _ ↦ rfl)
  hexagon_forward _ _ _ := by
    exact eulerSplicedHom_ext
      (TensorProduct.ext_threefold fun _ _ _ ↦ rfl) (TensorProduct.ext_threefold fun _ _ _ ↦ rfl)
  hexagon_reverse _ _ _ := by
    exact eulerSplicedHom_ext
      (tensor_ext_right3 fun _ _ _ ↦ rfl) (tensor_ext_right3 fun _ _ _ ↦ rfl)

/-- `EulerSplicedModule R S` is a symmetric monoidal category. -/
noncomputable instance eulerSplicedSymmetric {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} : SymmetricCategory (EulerSplicedModule R S) where
  symmetry _ _ := by
    exact eulerSplicedHom_ext
      (TensorProduct.ext' fun _ _ ↦ rfl) (TensorProduct.ext' fun _ _ ↦ rfl)

/-- Standard `HasExt` instance for `EulerSplicedModule R S`. -/
instance instHasExtEulerSplicedModule {R : Type u} [CommRing R] [Algebra ℚ R]
    {S : Submonoid R} : HasExt.{u + 1} (EulerSplicedModule R S) :=
  HasExt.standard (EulerSplicedModule R S)

end

end PaperLib.AlgebraicTopology.GreenleesRationalTorus
