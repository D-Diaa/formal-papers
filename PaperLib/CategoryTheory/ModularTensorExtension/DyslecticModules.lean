/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.OrderTwoAlgebra
public import TauCeti.CategoryTheory.Monoidal.Mod.Tensor
public import TauCeti.CategoryTheory.Monoidal.Mod.Limits
public import TauCeti.CategoryTheory.Monoidal.Mod.Colimits
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Semisimple.Split
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-!
# Dyslectic Modules over a Commutative Special Frobenius Algebra

Given a commutative special Frobenius algebra `A` in a `ℂ`-linear finite semisimple rigid braided
monoidal category `C`, this file equips:

1. `Mod C A` with its `ℂ`-linear abelian monoidal finite semisimple structure (via the Frobenius
   Maschke splitting into free modules and `TauCeti.IsFiniteSemisimpleCategory.of_natTrans`).
2. The full subcategory `LocalMod A` of dyslectic (local) `A`-modules—those satisfying
   `(β_ A M.X).hom ≫ (β_ M.X A).hom ≫ γ[A, M.X] = γ[A, M.X]`—with its `ℂ`-linear abelian
   finite semisimple braided monoidal structure.
3. The twist characterization of locality: when a balanced twist satisfies `θ_A = 𝟙 A`, an
   `A`-module `M` is local if and only if `θ_{M.X}` is an `A`-module endomorphism.

All categorical instances on `Mod C A` and `LocalMod A` are declared as `scoped instance` in
`CategoryTheory.DyslecticCondensation` so they compose seamlessly without affecting global
typeclass search outside the boson-condensation development.

## References

* A. Kirillov Jr. and V. Ostrik, *On a q-analogue of the McKay correspondence and the ADE
  classification of `sl_2` conformal field theories*, Adv. Math. 171 (2002), 183–227.
* A. Davydov, M. Müger, D. Nikshych, and V. Ostrik, *The Witt group of non-degenerate braided
  fusion categories*, J. Reine Angew. Math. 677 (2013), 135–177.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

namespace DyslecticCondensation

open MonoidalCategory BraidedCategory Limits
open scoped MonObj ZeroObject

/-! ### Additive, Linear, and Abelian Structure on `Mod C A` -/

section ModAbelian

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- Additive group structure on `A`-module morphisms inherited from `C`. -/
@[instance_reducible]
def modHomAddCommGroup [Preadditive C] [MonoidalPreadditive C] (M N : Mod C A) :
    AddCommGroup (M ⟶ N) where
  zero := Mod.Hom.mk' 0 (by simp)
  add f g := Mod.Hom.mk' (f.hom + g.hom) (by
    have hf := f.isModHom.smul_hom
    have hg := g.isModHom.smul_hom
    simp only [selfLeftAction_actionHomRight] at hf hg ⊢
    rw [Preadditive.comp_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, hf, hg])
  neg f := Mod.Hom.mk' (-f.hom) (by
    have hf := f.isModHom.smul_hom
    simp only [selfLeftAction_actionHomRight] at hf ⊢
    have hmap : A ◁ (-f.hom) = -(A ◁ f.hom) := (tensorLeft A).map_neg
    rw [Preadditive.comp_neg, hmap, Preadditive.neg_comp, hf])
  sub f g := Mod.Hom.mk' (f.hom - g.hom) (by
    have hf := f.isModHom.smul_hom
    have hg := g.isModHom.smul_hom
    simp only [selfLeftAction_actionHomRight] at hf hg ⊢
    have hmap : A ◁ (f.hom - g.hom) = A ◁ f.hom - A ◁ g.hom := (tensorLeft A).map_sub
    rw [Preadditive.comp_sub, hmap, Preadditive.sub_comp, hf, hg])
  nsmul n f := Mod.Hom.mk' (n • f.hom) (by
    have hf := f.isModHom.smul_hom
    simp only [selfLeftAction_actionHomRight] at hf ⊢
    have hmap : A ◁ (n • f.hom) = n • (A ◁ f.hom) := (tensorLeft A).map_nsmul
    rw [Preadditive.comp_nsmul, hmap, Preadditive.nsmul_comp, hf])
  zsmul z f := Mod.Hom.mk' (z • f.hom) (by
    have hf := f.isModHom.smul_hom
    simp only [selfLeftAction_actionHomRight] at hf ⊢
    have hmap : A ◁ (z • f.hom) = z • (A ◁ f.hom) := (tensorLeft A).map_zsmul
    rw [Preadditive.comp_zsmul, hmap, Preadditive.zsmul_comp, hf])
  add_assoc f g h := Mod.hom_ext _ _ (add_assoc f.hom g.hom h.hom)
  zero_add f := Mod.hom_ext _ _ (zero_add f.hom)
  add_zero f := Mod.hom_ext _ _ (add_zero f.hom)
  add_comm f g := Mod.hom_ext _ _ (add_comm f.hom g.hom)
  sub_eq_add_neg f g := Mod.hom_ext _ _ (sub_eq_add_neg f.hom g.hom)
  neg_add_cancel f := Mod.hom_ext _ _ (neg_add_cancel f.hom)
  nsmul_zero f := Mod.hom_ext _ _ (zero_nsmul f.hom)
  nsmul_succ n f := Mod.hom_ext _ _ (succ_nsmul f.hom n)
  zsmul_zero' f := Mod.hom_ext _ _ (zero_zsmul f.hom)
  zsmul_succ' n f := Mod.hom_ext _ _ (SubNegMonoid.zsmul_succ' n f.hom)
  zsmul_neg' n f := Mod.hom_ext _ _ (SubNegMonoid.zsmul_neg' n f.hom)

/-- Preadditive structure on `Mod C A` inherited from `C`. -/
scoped instance modPreadditive [Preadditive C] [MonoidalPreadditive C] :
    Preadditive (Mod C A) where
  homGroup M N := modHomAddCommGroup M N
  add_comp _ _ _ f g h := Mod.hom_ext _ _ (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := Mod.hom_ext _ _ (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

@[simp]
theorem mod_zero_hom [Preadditive C] [MonoidalPreadditive C] {M N : Mod C A} :
    (0 : M ⟶ N).hom = 0 := rfl

@[simp]
theorem mod_add_hom [Preadditive C] [MonoidalPreadditive C] {M N : Mod C A} (f g : M ⟶ N) :
    (f + g).hom = f.hom + g.hom := rfl

@[simp]
theorem mod_neg_hom [Preadditive C] [MonoidalPreadditive C] {M N : Mod C A} (f : M ⟶ N) :
    (-f).hom = -f.hom := rfl

@[simp]
theorem mod_sub_hom [Preadditive C] [MonoidalPreadditive C] {M N : Mod C A} (f g : M ⟶ N) :
    (f - g).hom = f.hom - g.hom := rfl

/-- The forgetful functor `Mod C A ⥤ C` is additive. -/
scoped instance modForget_additive [Preadditive C] [MonoidalPreadditive C] :
    (Mod.forget (D := C) A).Additive where
  map_add := rfl

/-- The forgetful functor `Mod C A ⥤ C` is faithful. -/
scoped instance modForget_faithful : (Mod.forget (D := C) A).Faithful where
  map_injective h := Mod.hom_ext _ _ h

/-- The forgetful functor `Mod C A ⥤ C` reflects isomorphisms. -/
scoped instance modForget_reflectsIsomorphisms :
    (Mod.forget (D := C) A).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    have _ : IsIso f.hom := hf
    have hinv : IsModHom A (inv f.hom) := ⟨by
      have hsm := f.isModHom.smul_hom
      simp only [selfLeftAction_actionHomRight] at hsm ⊢
      have h1 := congrArg (fun k ↦ A ◁ inv f.hom ≫ k ≫ inv f.hom) hsm.symm
      simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id,
        ← whiskerLeft_comp_assoc, IsIso.inv_hom_id, whiskerLeft_id, Category.id_comp] at h1
      exact h1⟩
    refine ⟨⟨Mod.Hom.mk' (inv f.hom) hinv.smul_hom, ?_, ?_⟩⟩
    · ext; exact IsIso.hom_inv_id f.hom
    · ext; exact IsIso.inv_hom_id f.hom

/-- `𝕜`-linear structure on `Mod C A` inherited from `C`. -/
scoped instance modLinear (𝕜 : Type w) [Semiring 𝕜] [Preadditive C] [Linear 𝕜 C]
    [MonoidalPreadditive C] [MonoidalLinear 𝕜 C] : Linear 𝕜 (Mod C A) where
  homModule M N :=
    { smul c f := Mod.Hom.mk' (c • f.hom) (by
        have hf := f.isModHom.smul_hom
        simp only [selfLeftAction_actionHomRight] at hf ⊢
        rw [Linear.comp_smul, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hf])
      one_smul f := Mod.hom_ext _ _ (one_smul 𝕜 f.hom)
      mul_smul a b f := Mod.hom_ext _ _ (mul_smul a b f.hom)
      smul_zero a := Mod.hom_ext _ _ (smul_zero a)
      smul_add a f g := Mod.hom_ext _ _ (smul_add a f.hom g.hom)
      add_smul a b f := Mod.hom_ext _ _ (add_smul a b f.hom)
      zero_smul f := Mod.hom_ext _ _ (zero_smul 𝕜 f.hom) }
  smul_comp _ _ _ c f g := Mod.hom_ext _ _ (Linear.smul_comp _ _ _ c f.hom g.hom)
  comp_smul _ _ _ f c g := Mod.hom_ext _ _ (Linear.comp_smul _ _ _ f.hom c g.hom)

@[simp]
theorem mod_smul_hom {𝕜 : Type w} [Semiring 𝕜] [Preadditive C] [Linear 𝕜 C]
    [MonoidalPreadditive C] [MonoidalLinear 𝕜 C] {M N : Mod C A} (c : 𝕜) (f : M ⟶ N) :
    (c • f).hom = c • f.hom := rfl

/-- The forgetful functor `Mod C A ⥤ C` is `𝕜`-linear. -/
scoped instance modForget_linear (𝕜 : Type w) [Semiring 𝕜] [Preadditive C] [Linear 𝕜 C]
    [MonoidalPreadditive C] [MonoidalLinear 𝕜 C] : (Mod.forget (D := C) A).Linear 𝕜 where
  map_smul _ _ := rfl

/-- Tensoring on the left in a rigid category preserves small colimits. -/
scoped instance rigid_tensorLeft_preservesColimits [RigidCategory C] (X : C) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  let _ : (tensorLeft X).IsLeftAdjoint := TauCeti.isLeftAdjoint_tensorLeft X
  inferInstance

/-- Tensoring on the right in a rigid category preserves small colimits. -/
scoped instance rigid_tensorRight_preservesColimits [RigidCategory C] (X : C) :
    PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X) :=
  let _ : (MonoidalCategory.tensorRight X).IsLeftAdjoint := TauCeti.isLeftAdjoint_tensorRight X
  inferInstance

/-- In a rigid monoidal category, `actionLeft C X` preserves all small colimits because it is
naturally isomorphic to the left adjoint `tensorLeft X`. -/
scoped instance rigid_actionLeft_preservesColimits [RigidCategory C] (X : C) :
    PreservesColimitsOfSize.{0, 0} (MonoidalLeftAction.actionLeft C X) :=
  let e : tensorLeft X ≅ MonoidalLeftAction.actionLeft C X :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
      change X ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ X ◁ f
      rw [Category.comp_id, Category.id_comp])
  preservesColimits_of_natIso e

/-- The monoidal category `Mod C A` inherits `MonoidalPreadditive` from `C`. -/
scoped instance modMonoidalPreadditive [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
    [RigidCategory C] [HasCoequalizers C] [IsCommMonObj A] :
    MonoidalPreadditive (Mod C A) where
  whiskerLeft_zero := by
    intro M N K
    apply Mod.hom_ext; apply Mod.tensor_hom_ext
    simp
  zero_whiskerRight := by
    intro M N K
    apply Mod.hom_ext; apply Mod.tensor_hom_ext
    simp
  whiskerLeft_add := by
    intro M N K f g
    apply Mod.hom_ext; apply Mod.tensor_hom_ext
    simp [Preadditive.comp_add, Preadditive.add_comp]
  add_whiskerRight := by
    intro M N K f g
    apply Mod.hom_ext; apply Mod.tensor_hom_ext
    simp [Preadditive.comp_add, Preadditive.add_comp]

/-- The monoidal category `Mod C A` inherits `MonoidalLinear 𝕜` from `C`. -/
scoped instance modMonoidalLinear (𝕜 : Type w) [Semiring 𝕜] [Preadditive C] [Linear 𝕜 C]
    [MonoidalPreadditive C] [MonoidalLinear 𝕜 C] [BraidedCategory C] [RigidCategory C]
    [HasCoequalizers C] [IsCommMonObj A] : MonoidalLinear 𝕜 (Mod C A) where
  whiskerLeft_smul M _ _ r f := by
    apply Mod.hom_ext; apply Mod.tensor_hom_ext
    simp [Linear.comp_smul, Linear.smul_comp]
  smul_whiskerRight r _ _ f K := by
    apply Mod.hom_ext; apply Mod.tensor_hom_ext
    simp [Linear.comp_smul, Linear.smul_comp]

/-- `Mod C A` is an abelian category whenever `C` is a rigid abelian monoidal category with
`MonoidalPreadditive C`. -/
noncomputable scoped instance modAbelian [Abelian C] [MonoidalPreadditive C] [RigidCategory C] :
    Abelian (Mod C A) := by
  let _ : HasFiniteProducts (Mod C A) :=
    ⟨fun n ↦ Mod.hasLimitsOfShape (J := Discrete (Fin n))⟩
  let _ : HasLimitsOfShape WalkingParallelPair (Mod C A) :=
    Mod.hasLimitsOfShape (D := C) (A := A) (J := WalkingParallelPair)
  let _ : HasColimitsOfShape WalkingParallelPair (Mod C A) :=
    Mod.hasColimitsOfShape (D := C) (A := A) (J := WalkingParallelPair)
  let _ : HasKernels (Mod C A) := inferInstance
  let _ : HasCokernels (Mod C A) := inferInstance
  have _ : PreservesLimitsOfShape WalkingParallelPair (Mod.forget (D := C) A) :=
    preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape (Mod.forget (D := C) A)
  have _ : PreservesColimitsOfShape WalkingParallelPair (Mod.forget (D := C) A) :=
    preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape
      (Mod.forget (D := C) A)
  have _ : ∀ {M N : Mod C A} (f : M ⟶ N), IsIso (Abelian.coimageImageComparison f) := by
    intro M N f
    have _ : IsIso ((Mod.forget (D := C) A).map (Abelian.coimageImageComparison f)) := by
      let e := Abelian.PreservesCoimageImageComparison.iso (Mod.forget (D := C) A) f
      rw [Arrow.isIso_iff_isIso_of_isIso e.hom]
      exact inferInstance
    exact isIso_of_reflects_iso _ (Mod.forget (D := C) A)
  exact Abelian.ofCoimageImageComparisonIsIso

/-! ### Finite Semisimplicity of `Mod C A` via Frobenius Maschke Splitting -/

section FrobeniusSemisimple

variable [BraidedCategory C] [IsCommMonObj A] [SpecialFrobeniusAlgebra A]

/-- The underlying morphism `M.X ⟶ A ⊗ M.X` of the Frobenius splitting of a module `M` into its
free module `A ⊗ M.X`. -/
noncomputable def frobSplitHom (M : Mod C A) : M.X ⟶ A ⊗ M.X :=
  (λ_ M.X).inv ≫
    ((SpecialFrobeniusAlgebra.specialIso (A := A)).inv ≫
      SpecialFrobeniusAlgebra.copairing (A := A)) ▷ M.X ≫
    (α_ A A M.X).hom ≫ A ◁ γ[A, M.X]

theorem frobSplitHom_isModHom (M : Mod C A) :
    γ[A, M.X] ≫ frobSplitHom M =
      A ◁ frobSplitHom M ≫ ((TauCeti.freeMod A).obj M.X).mod.smul := by
  let s := (SpecialFrobeniusAlgebra.specialIso (A := A)).inv
  let c₀ := SpecialFrobeniusAlgebra.copairing (A := A)
  let c := s ≫ c₀
  have hs : (ρ_ A).inv ≫ A ◁ s ≫ (ρ_ A).hom = (λ_ A).inv ≫ s ▷ A ≫ (λ_ A).hom := by
    have hbr := braiding_naturality_left s A
    rw [braiding_tensorUnit_left] at hbr
    have h1 := congrArg (fun k ↦ (λ_ A).inv ≫ k ≫ (ρ_ A).hom) hbr
    simpa only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id,
      Iso.hom_inv_id_assoc] using h1.symm
  have hfrob :
      (ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ μ[A] ▷ A =
        (λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
    calc (ρ_ A).inv ≫ A ◁ (s ≫ c₀) ≫ (α_ A A A).inv ≫ μ[A] ▷ A
        = ((ρ_ A).inv ≫ A ◁ s ≫ (ρ_ A).hom) ≫
            ((ρ_ A).inv ≫ A ◁ c₀ ≫ (α_ A A A).inv ≫ μ[A] ▷ A) := by
            simp only [whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc]
      _ = ((λ_ A).inv ≫ s ▷ A ≫ (λ_ A).hom) ≫
            ((λ_ A).inv ≫ c₀ ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) := by
            rw [hs, SpecialFrobeniusAlgebra.frobenius]
      _ = (λ_ A).inv ≫ (s ≫ c₀) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
            simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
  simp only [frobSplitHom, TauCeti.freeMod_smul]
  have hL : γ[A, M.X] ≫ (λ_ M.X).inv ≫ c ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] =
      ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ M.X ≫
        (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] := by
    have hmul : A ◁ (A ◁ γ[A, M.X]) ≫ A ◁ γ[A, M.X] =
        A ◁ (α_ A A M.X).inv ≫ A ◁ (μ[A] ▷ M.X) ≫ A ◁ γ[A, M.X] := by
      rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp,
        ModObj.mul_smul_self_flip]
    have hcoh : (λ_ (A ⊗ M.X)).inv ≫ c ▷ (A ⊗ M.X) ≫ (α_ A A (A ⊗ M.X)).hom ≫
        A ◁ (α_ A A M.X).inv ≫ A ◁ (μ[A] ▷ M.X) =
        ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ M.X ≫
          (α_ A A M.X).hom := by
      simp only [comp_whiskerRight, Category.assoc]
      have h1 : (λ_ (A ⊗ M.X)).inv ≫ c ▷ (A ⊗ M.X) =
          (λ_ A).inv ▷ M.X ≫ (c ▷ A) ▷ M.X ≫ (α_ (A ⊗ A) A M.X).hom := by
        have hlam : (λ_ (A ⊗ M.X)).inv = (λ_ A).inv ▷ M.X ≫ (α_ (𝟙_ C) A M.X).hom := by
          monoidal
        rw [hlam, Category.assoc, ← associator_naturality_left]
      rw [reassoc_of% h1]
      congr 2
      have hpent :
          (α_ (A ⊗ A) A M.X).hom ≫ (α_ A A (A ⊗ M.X)).hom ≫ A ◁ (α_ A A M.X).inv =
          (α_ A A A).hom ▷ M.X ≫ (α_ A (A ⊗ A) M.X).hom := by
        monoidal
      rw [reassoc_of% hpent]
      congr 1
      rw [associator_naturality_middle]
    calc γ[A, M.X] ≫ (λ_ M.X).inv ≫ c ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ γ[A, M.X]
        = (λ_ (A ⊗ M.X)).inv ≫ (𝟙_ C) ◁ γ[A, M.X] ≫ c ▷ M.X ≫ (α_ A A M.X).hom ≫
            A ◁ γ[A, M.X] := by
          rw [leftUnitor_inv_naturality_assoc]; rfl
      _ = (λ_ (A ⊗ M.X)).inv ≫ c ▷ (A ⊗ M.X) ≫ (A ⊗ A) ◁ γ[A, M.X] ≫
            (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] := by
          rw [← whisker_exchange_assoc]
      _ = (λ_ (A ⊗ M.X)).inv ≫ c ▷ (A ⊗ M.X) ≫ (α_ A A (A ⊗ M.X)).hom ≫
            A ◁ (A ◁ γ[A, M.X]) ≫ A ◁ γ[A, M.X] := by
          rw [associator_naturality_right_assoc]
      _ = (λ_ (A ⊗ M.X)).inv ≫ c ▷ (A ⊗ M.X) ≫ (α_ A A (A ⊗ M.X)).hom ≫
            A ◁ (α_ A A M.X).inv ≫ A ◁ (μ[A] ▷ M.X) ≫ A ◁ γ[A, M.X] := by
          rw [hmul]
      _ = ((λ_ A).inv ≫ c ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ M.X ≫
            (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] := by
          rw [reassoc_of% hcoh]
  have hR : A ◁ ((λ_ M.X).inv ≫ c ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ γ[A, M.X]) ≫
        (α_ A A M.X).inv ≫ μ[A] ▷ M.X =
      ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ M.X ≫
        (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] := by
    have hcoh : A ◁ (λ_ M.X).inv ≫ A ◁ (c ▷ M.X) ≫ A ◁ (α_ A A M.X).hom ≫
        (α_ A A (A ⊗ M.X)).inv ≫ μ[A] ▷ (A ⊗ M.X) =
        ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ M.X ≫
          (α_ A A M.X).hom := by
      simp only [comp_whiskerRight, Category.assoc]
      rw [associator_naturality_left]
      have h1 : A ◁ (λ_ M.X).inv ≫ A ◁ (c ▷ M.X) =
          (ρ_ A).inv ▷ M.X ≫ (A ◁ c) ▷ M.X ≫ (α_ A (A ⊗ A) M.X).hom := by
        rw [associator_naturality_middle, triangle_assoc_comp_right_inv_assoc]
      rw [reassoc_of% h1]
      congr 2
      have hpent :
          (α_ A (A ⊗ A) M.X).hom ≫ A ◁ (α_ A A M.X).hom ≫ (α_ A A (A ⊗ M.X)).inv =
          (α_ A A A).inv ▷ M.X ≫ (α_ (A ⊗ A) A M.X).hom := by
        monoidal
      rw [reassoc_of% hpent]
    calc A ◁ ((λ_ M.X).inv ≫ c ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ γ[A, M.X]) ≫
            (α_ A A M.X).inv ≫ μ[A] ▷ M.X
        = A ◁ (λ_ M.X).inv ≫ A ◁ (c ▷ M.X) ≫ A ◁ (α_ A A M.X).hom ≫
            A ◁ (A ◁ γ[A, M.X]) ≫ (α_ A A M.X).inv ≫ μ[A] ▷ M.X := by
          simp only [whiskerLeft_comp, Category.assoc]
      _ = A ◁ (λ_ M.X).inv ≫ A ◁ (c ▷ M.X) ≫ A ◁ (α_ A A M.X).hom ≫
            (α_ A A (A ⊗ M.X)).inv ≫ (A ⊗ A) ◁ γ[A, M.X] ≫ μ[A] ▷ M.X := by
          rw [associator_inv_naturality_right_assoc]
      _ = A ◁ (λ_ M.X).inv ≫ A ◁ (c ▷ M.X) ≫ A ◁ (α_ A A M.X).hom ≫
            (α_ A A (A ⊗ M.X)).inv ≫ μ[A] ▷ (A ⊗ M.X) ≫ A ◁ γ[A, M.X] := by
          rw [← whisker_exchange]
      _ = ((ρ_ A).inv ≫ A ◁ c ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ M.X ≫
            (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] := by
          rw [reassoc_of% hcoh]
  exact hL.trans (by rw [← hfrob, ← hR])

/-- The natural Frobenius splitting `M ⟶ freeMod A M.X` of every `A`-module into its free
module. -/
noncomputable def frobSplitNatTrans :
    𝟭 (Mod C A) ⟶ Mod.forget (D := C) A ⋙ TauCeti.freeMod A where
  app M := Mod.Hom.mk' (frobSplitHom M) (frobSplitHom_isModHom M)
  naturality M N f := by
    apply Mod.hom_ext
    change f.hom ≫ frobSplitHom N = frobSplitHom M ≫ A ◁ f.hom
    let c := (SpecialFrobeniusAlgebra.specialIso (A := A)).inv ≫
      SpecialFrobeniusAlgebra.copairing (A := A)
    have hf := f.isModHom.smul_hom
    simp only [selfLeftAction_actionHomRight] at hf
    change f.hom ≫ (λ_ N.X).inv ≫ c ▷ N.X ≫ (α_ A A N.X).hom ≫ A ◁ γ[A, N.X] =
      ((λ_ M.X).inv ≫ c ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ γ[A, M.X]) ≫ A ◁ f.hom
    calc f.hom ≫ (λ_ N.X).inv ≫ c ▷ N.X ≫ (α_ A A N.X).hom ≫ A ◁ γ[A, N.X]
        = (λ_ M.X).inv ≫ (𝟙_ C) ◁ f.hom ≫ c ▷ N.X ≫ (α_ A A N.X).hom ≫ A ◁ γ[A, N.X] := by
          rw [leftUnitor_inv_naturality_assoc]
      _ = (λ_ M.X).inv ≫ c ▷ M.X ≫ (A ⊗ A) ◁ f.hom ≫ (α_ A A N.X).hom ≫ A ◁ γ[A, N.X] := by
          rw [← whisker_exchange_assoc]
      _ = (λ_ M.X).inv ≫ c ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ (A ◁ f.hom ≫ γ[A, N.X]) := by
          rw [associator_naturality_right_assoc, ← whiskerLeft_comp]
      _ = (λ_ M.X).inv ≫ c ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ γ[A, M.X] ≫ A ◁ f.hom := by
          rw [← hf, whiskerLeft_comp]
      _ = ((λ_ M.X).inv ≫ c ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ γ[A, M.X]) ≫ A ◁ f.hom := by
          simp only [Category.assoc]

theorem frobSplit_retract (M : Mod C A) :
    (frobSplitNatTrans (A := A)).app M ≫ (TauCeti.freeModAdjunction A).counit.app M = 𝟙 M := by
  apply Mod.hom_ext
  change frobSplitHom M ≫ ((TauCeti.freeModAdjunction A).counit.app M).hom = 𝟙 M.X
  rw [TauCeti.freeModAdjunction_counit_app, TauCeti.freeModDesc_hom, whiskerLeft_id,
    Category.id_comp]
  dsimp only [frobSplitHom, Functor.id_obj]
  rw [Category.assoc, Category.assoc, Category.assoc, ModObj.mul_smul_self_flip,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Category.assoc,
    SpecialFrobeniusAlgebra.copairing_mul, Iso.inv_hom_id_assoc]
  have hone := ModObj.one_smul (M := A) (X := M.X)
  simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso] at hone
  rw [hone, Iso.inv_hom_id]

/-- Every `A`-module category over a commutative special Frobenius algebra in a finite semisimple
abelian rigid braided category is finite semisimple. -/
scoped instance modIsFiniteSemisimple [Abelian C] [TauCeti.IsFiniteSemisimpleCategory C]
    [MonoidalPreadditive C] [RigidCategory C] : TauCeti.IsFiniteSemisimpleCategory (Mod C A) := by
  have _ : PreservesLimitsOfShape WalkingCospan (Mod.forget (D := C) A) :=
    preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape (Mod.forget (D := C) A)
  have _ : ∀ M : Mod C A, IsSplitMono ((frobSplitNatTrans (A := A)).app M) := fun M ↦
    IsSplitMono.mk' ⟨(TauCeti.freeModAdjunction A).counit.app M, frobSplit_retract M⟩
  exact TauCeti.IsFiniteSemisimpleCategory.of_natTrans
    (Mod.forget (D := C) A) (TauCeti.freeMod A) (frobSplitNatTrans (A := A))

end FrobeniusSemisimple

end ModAbelian

/-! ### Dyslectic (Local) Modules and Twist Characterization -/

section LocalModules

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An `A`-module `M` is *local* (or *dyslectic*) if the double braiding of `A` with `M.X`
acts trivially on the module action `γ[A, M.X]`. -/
def isLocal (A : C) [MonObj A] : ObjectProperty (Mod C A) :=
  fun M ↦ (β_ A M.X).hom ≫ (β_ M.X A).hom ≫ γ[A, M.X] = γ[A, M.X]

/-- The category of dyslectic (local) `A`-modules as a full subcategory of `Mod C A`. -/
abbrev LocalMod (A : C) [MonObj A] := (isLocal A).FullSubcategory

variable {A : C} [MonObj A]

/-- Equivalent form of locality: braiding `M` over `A` agrees with the inverse braiding of `A`
over `M` before applying the action. -/
theorem isLocal_braiding_eq_inv {M : Mod C A} (hM : isLocal A M) :
    (β_ M.X A).hom ≫ γ[A, M.X] = (β_ A M.X).inv ≫ γ[A, M.X] := by
  rw [← cancel_epi (β_ A M.X).hom, Iso.hom_inv_id_assoc]
  exact hM

/-- Equivalent form of locality using inverse double braiding. -/
theorem isLocal_inv_double {M : Mod C A} (hM : isLocal A M) :
    (β_ M.X A).inv ≫ (β_ A M.X).inv ≫ γ[A, M.X] = γ[A, M.X] := by
  rw [← isLocal_braiding_eq_inv hM, Iso.inv_hom_id_assoc]

/-- Under any balanced twist with `θ_A = 𝟙 A`, an `A`-module `M` is local if and only if
`θ_{M.X}` is an `A`-module endomorphism. -/
theorem isLocal_iff_isModHom_twist [TauCeti.BalancedCategory C]
    (hA : TauCeti.BalancedCategory.twist.hom.app A = 𝟙 A) (M : Mod C A) :
    isLocal A M ↔ γ[A, M.X] ≫ TauCeti.BalancedCategory.twist.hom.app M.X =
      A ◁ TauCeti.BalancedCategory.twist.hom.app M.X ≫ γ[A, M.X] := by
  have htw := TauCeti.BalancedCategory.twist_tensor A M.X
  dsimp only [Functor.id_obj] at htw
  rw [hA, id_tensorHom] at htw
  have hnat := TauCeti.BalancedCategory.twist.hom.naturality γ[A, M.X]
  dsimp only [Functor.id_map, Functor.id_obj, selfLeftAction_actionObj] at hnat
  rw [htw, Category.assoc, Category.assoc] at hnat
  constructor
  · intro hloc
    rw [hnat, hloc]
  · intro hmod
    dsimp only [isLocal]
    rw [← cancel_epi (A ◁ TauCeti.BalancedCategory.twist.hom.app M.X)]
    exact hnat.symm.trans hmod

/-- Under the spherical pivotal twist `pivTwist` with `pivTwist A = 𝟙 A`, an `A`-module `M` is
local if and only if `pivTwist M.X` is an `A`-module endomorphism. -/
theorem isLocal_iff_isModHom_pivTwist [RigidCategory C] [TauCeti.PivotalCategory C]
    (hA : pivTwist A = 𝟙 A) (M : Mod C A) :
    isLocal A M ↔ γ[A, M.X] ≫ pivTwist M.X = A ◁ pivTwist M.X ≫ γ[A, M.X] := by
  have htw := pivTwist_tensor A M.X
  rw [hA, id_tensorHom] at htw
  have hnat := (pivTwist_naturality γ[A, M.X]).symm
  dsimp only [selfLeftAction_actionObj] at hnat
  rw [htw, Category.assoc, Category.assoc] at hnat
  have hinv : A ◁ pivTwistInv M.X ≫ A ◁ pivTwist M.X = 𝟙 (A ⊗ M.X) := by
    rw [← whiskerLeft_comp, pivTwist_inv_hom, whiskerLeft_id]
  constructor
  · intro hloc
    rw [hnat, hloc]
  · intro hmod
    have h1 := congrArg (A ◁ pivTwistInv M.X ≫ ·) (hnat.symm.trans hmod)
    simp only [← Category.assoc, hinv, Category.id_comp] at h1
    simpa only [isLocal, Category.assoc] using h1

/-- Locality is closed under isomorphisms of `A`-modules. -/
scoped instance isLocal_isClosedUnderIsomorphisms :
    (isLocal A).IsClosedUnderIsomorphisms where
  of_iso {M N} e hM := by
    dsimp only [isLocal] at hM ⊢
    have _ : IsIso e.hom.hom := ((Mod.forget (D := C) A).mapIso e).isIso_hom
    have he' := e.hom.isModHom.smul_hom
    simp only [selfLeftAction_actionHomRight] at he'
    rw [← cancel_epi (A ◁ e.hom.hom), braiding_naturality_right_assoc,
      braiding_naturality_left_assoc, ← he', reassoc_of% hM]

/-- Locality is closed under limits of any shape in `Mod C A`. -/
scoped instance isLocal_isClosedUnderLimitsOfShape {J : Type*} [Category* J]
    [HasLimitsOfShape J C] : (isLocal A).IsClosedUnderLimitsOfShape J := by
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  have _ : PreservesLimitsOfShape J (Mod.forget (D := C) A) :=
    preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape (Mod.forget (D := C) A)
  have hc' : IsLimit ((Mod.forget (D := C) A).mapCone (limit.cone F)) :=
    isLimitOfPreserves _ (limit.isLimit F)
  apply hc'.hom_ext
  intro j
  have hp := (limit.π F j).isModHom.smul_hom
  simp only [selfLeftAction_actionHomRight] at hp
  change ((β_ A (limit F).X).hom ≫ (β_ (limit F).X A).hom ≫ γ[A, (limit F).X]) ≫
    (limit.π F j).hom = γ[A, (limit F).X] ≫ (limit.π F j).hom
  rw [Category.assoc, Category.assoc, hp, ← braiding_naturality_left_assoc,
    ← braiding_naturality_right_assoc]
  exact congrArg (A ◁ (limit.π F j).hom ≫ ·) (hF j)

/-- Locality is closed under subobjects in `Mod C A` when `C` is abelian and rigid. -/
scoped instance isLocal_isClosedUnderSubobjects [Abelian C] [MonoidalPreadditive C]
    [RigidCategory C] : (isLocal A).IsClosedUnderSubobjects := by
  refine ObjectProperty.IsClosedUnderSubobjects.mk fun {M N} f _ hN ↦ ?_
  dsimp only [isLocal] at hN ⊢
  have _ : PreservesLimitsOfShape WalkingCospan (Mod.forget (D := C) A) :=
    preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape (Mod.forget (D := C) A)
  have _ : Mono f.hom := Functor.map_mono (Mod.forget (D := C) A) f
  have hsm := f.isModHom.smul_hom
  simp only [selfLeftAction_actionHomRight] at hsm
  rw [← cancel_mono f.hom, Category.assoc, Category.assoc, hsm,
    ← braiding_naturality_left_assoc, ← braiding_naturality_right_assoc, hN]

/-- Locality is closed under quotients in `Mod C A` when `C` is abelian and rigid. -/
scoped instance isLocal_isClosedUnderQuotients [Abelian C] [MonoidalPreadditive C]
    [RigidCategory C] : (isLocal A).IsClosedUnderQuotients := by
  refine ObjectProperty.IsClosedUnderQuotients.mk fun {M N} f _ hM ↦ ?_
  dsimp only [isLocal] at hM ⊢
  have _ : PreservesColimitsOfShape WalkingSpan (Mod.forget (D := C) A) :=
    preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape
      (Mod.forget (D := C) A)
  have _ : Epi f.hom := Functor.map_epi (Mod.forget (D := C) A) f
  have _ : Epi (A ◁ f.hom) := Functor.map_epi (tensorLeft A) f.hom
  have hsm := f.isModHom.smul_hom
  simp only [selfLeftAction_actionHomRight] at hsm
  rw [← cancel_epi (A ◁ f.hom), braiding_naturality_right_assoc,
    braiding_naturality_left_assoc, ← hsm, reassoc_of% hM]

/-- `isLocal A` contains a zero object. -/
scoped instance isLocal_containsZero [Abelian C] [MonoidalPreadditive C] [RigidCategory C] :
    (isLocal A).ContainsZero := by
  refine ⟨0, Limits.isZero_zero _, ?_⟩
  have _ : PreservesLimitsOfShape (Discrete PEmpty.{1}) (Mod.forget (D := C) A) :=
    preservesLimitOfShape_of_createsLimitsOfShape_and_hasLimitsOfShape (Mod.forget (D := C) A)
  have h0 : IsZero ((0 : Mod C A).X) :=
    (Mod.forget (D := C) A).map_isZero (Limits.isZero_zero (Mod C A))
  exact h0.eq_of_tgt _ _

/-- `isLocal A` is closed under finite products. -/
scoped instance isLocal_isClosedUnderFiniteProducts [Abelian C] :
    (isLocal A).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := isLocal_isClosedUnderLimitsOfShape

/-- `LocalMod A` is an abelian category when `C` is rigid abelian with `MonoidalPreadditive C`. -/
noncomputable scoped instance localModAbelian [Abelian C] [MonoidalPreadditive C]
    [RigidCategory C] : Abelian (LocalMod A) :=
  inferInstance

/-- `LocalMod A` is `𝕜`-linear. -/
scoped instance localModLinear (𝕜 : Type w) [Semiring 𝕜] [Preadditive C] [Linear 𝕜 C]
    [MonoidalPreadditive C] [MonoidalLinear 𝕜 C] : Linear 𝕜 (LocalMod A) :=
  inferInstance

/-- `LocalMod A` is finite semisimple when `A` is a commutative special Frobenius algebra. -/
scoped instance localModIsFiniteSemisimple [Abelian C]
    [TauCeti.IsFiniteSemisimpleCategory C] [MonoidalPreadditive C]
    [RigidCategory C] [IsCommMonObj A] [SpecialFrobeniusAlgebra A] :
    TauCeti.IsFiniteSemisimpleCategory (LocalMod A) := by
  have _ : (isLocal A).ι.PreservesMonomorphisms :=
    (isLocal A).preservesMonomorphisms_ι_of_isNormalEpiCategory
  have _ : SplitMonoCategory (LocalMod A) := ⟨fun {X Y} m _ ↦ by
    have _ : Mono ((isLocal A).ι.map m) := Functor.map_mono (isLocal A).ι m
    have _ : IsSplitMono ((isLocal A).ι.map m) := isSplitMono_of_mono _
    refine IsSplitMono.mk' ⟨ObjectProperty.homMk (retraction ((isLocal A).ι.map m)), ?_⟩
    apply ObjectProperty.hom_ext
    exact IsSplitMono.id ((isLocal A).ι.map m)⟩
  exact TauCeti.IsFiniteSemisimpleCategory.of_faithful (isLocal A).ι

/-! ### Monoidal and Braided Structure on `LocalMod A` -/

section LocalBraided

omit [MonObj A] in
/-- Pure Yang–Baxter coherence identity used to descend the braiding to `M ⊗_A N` for local
modules. -/
private lemma braided_tensor_coh (X Y : C) :
    (β_ (X ⊗ A) Y).hom ≫ Y ◁ (β_ X A).hom =
      (α_ X A Y).hom ≫ (β_ X (A ⊗ Y)).hom ≫ (β_ A Y).hom ▷ X ≫ (α_ Y A X).hom := by
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc]
  rw [yang_baxter]

omit [MonObj A] in
/-- The inverse of `braided_tensor_coh`, used to descend the inverse braiding to `N ⊗_A M`. -/
private lemma braided_tensor_coh_inv (X Y : C) :
    (β_ A Y).inv ▷ X ≫ (β_ X (A ⊗ Y)).inv =
      (α_ Y A X).hom ≫ Y ◁ (β_ X A).inv ≫ (β_ (X ⊗ A) Y).inv ≫ (α_ X A Y).hom := by
  have h := braided_tensor_coh (A := A) X Y
  have h1 := congrArg (fun f ↦
    (α_ Y A X).hom ≫ Y ◁ (β_ X A).inv ≫ (β_ (X ⊗ A) Y).inv ≫ f ≫
      (α_ Y A X).inv ≫ (β_ A Y).inv ▷ X ≫ (β_ X (A ⊗ Y)).inv) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
    whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    id_whiskerRight, Iso.hom_inv_id, Category.comp_id] at h1
  exact h1

/-- The regular module `Mod.regular A` is local because `A` is commutative. -/
theorem isLocal_regular [IsCommMonObj A] : isLocal A (Mod.regular A) := by
  dsimp only [isLocal]
  change (β_ A A).hom ≫ (β_ A A).hom ≫ μ[A] = μ[A]
  rw [IsCommMonObj.mul_comm, IsCommMonObj.mul_comm]

variable [RigidCategory C] [HasCoequalizers C] [IsCommMonObj A]

/-- The balanced tensor product `M ⊗_A N` of two local `A`-modules is again local. -/
theorem isLocal_tensor {M N : Mod C A} (hM : isLocal A M) (hN : isLocal A N) :
    isLocal A (M ⊗ N) := by
  dsimp only [isLocal]
  have _ : Epi (A ◁ Mod.tensorπ M N) := Functor.map_epi (tensorLeft A) _
  rw [← cancel_epi (A ◁ Mod.tensorπ M N), braiding_naturality_right_assoc,
    braiding_naturality_left_assoc, Mod.whiskerLeft_tensorπ_smul]
  rw [braiding_tensor_right_hom_assoc, braiding_tensor_left_hom_assoc]
  simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, isLocal_braiding_eq_inv hM,
    Mod.tensorπ_condition, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc, Category.assoc, hN, ← Mod.tensorπ_condition,
    ← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc]

/-- The object property `isLocal A` is monoidal in `Mod C A`. -/
scoped instance isLocal_isMonoidal : (isLocal A).IsMonoidal where
  prop_unit := isLocal_regular
  prop_tensor _ _ hM hN := isLocal_tensor hM hN

/-- For local `M`, `(β_ M.X N.X).hom ≫ tensorπ N M` descends through `tensorπ M N`. -/
theorem local_braiding_tensorπ_condition {M N : Mod C A} (hM : isLocal A M) :
    ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ N.X ≫ (β_ M.X N.X).hom ≫ Mod.tensorπ N M =
      (α_ M.X A N.X).hom ≫ M.X ◁ γ[A, N.X] ≫ (β_ M.X N.X).hom ≫ Mod.tensorπ N M := by
  rw [← isLocal_braiding_eq_inv hM, comp_whiskerRight, Category.assoc,
    braiding_naturality_left_assoc, braiding_naturality_left_assoc,
    braiding_naturality_right_assoc, Mod.smul_whiskerRight_tensorπ,
    reassoc_of% (braided_tensor_coh (A := A) M.X N.X)]

/-- The descended braiding `M ⊗_A N ⟶ N ⊗_A M` is `A`-linear. -/
theorem local_smul_tensorDesc_braiding {M N : Mod C A} (hM : isLocal A M) :
    γ[A, (M ⊗ N).X] ≫
        Mod.tensorDesc ((β_ M.X N.X).hom ≫ Mod.tensorπ N M)
          (local_braiding_tensorπ_condition hM) =
      A ◁ Mod.tensorDesc ((β_ M.X N.X).hom ≫ Mod.tensorπ N M)
          (local_braiding_tensorπ_condition hM) ≫
        γ[A, (N ⊗ M).X] := by
  have _ : Epi (A ◁ Mod.tensorπ M N) := Functor.map_epi (tensorLeft A) _
  rw [← cancel_epi (A ◁ Mod.tensorπ M N), Mod.whiskerLeft_tensorπ_smul_assoc,
    Mod.tensorπ_tensorDesc, Mod.whiskerLeft_tensorπ_tensorDesc_assoc, whiskerLeft_comp_assoc,
    Mod.whiskerLeft_tensorπ_smul, Mod.smul_whiskerRight_tensorπ, braiding_naturality_left_assoc]
  simp

/-- For local `M`, `(β_ M.X N.X).inv ≫ tensorπ M N` descends through `tensorπ N M`. -/
theorem local_braiding_inv_tensorπ_condition {M N : Mod C A} (hM : isLocal A M) :
    ((β_ A N.X).inv ≫ γ[A, N.X]) ▷ M.X ≫ (β_ M.X N.X).inv ≫ Mod.tensorπ M N =
      (α_ N.X A M.X).hom ≫ N.X ◁ γ[A, M.X] ≫ (β_ M.X N.X).inv ≫ Mod.tensorπ M N := by
  rw [comp_whiskerRight, Category.assoc, braiding_inv_naturality_left_assoc,
    reassoc_of% (braided_tensor_coh_inv (A := A) M.X N.X), ← Mod.tensorπ_condition,
    ← braiding_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc, isLocal_inv_double hM]

/-- The braiding morphism `M ⊗_A N ⟶ N ⊗_A M` in `Mod C A` for local `M`. -/
noncomputable def localBraidingHom (M N : LocalMod A) : M.obj ⊗ N.obj ⟶ N.obj ⊗ M.obj :=
  Mod.Hom.mk'
    (Mod.tensorDesc ((β_ M.obj.X N.obj.X).hom ≫ Mod.tensorπ N.obj M.obj)
      (local_braiding_tensorπ_condition M.property))
    (local_smul_tensorDesc_braiding M.property)

/-- The inverse braiding morphism `N ⊗_A M ⟶ M ⊗_A N` in `C` for local `M`. -/
noncomputable def localBraidingInvC (M N : LocalMod A) :
    (N.obj ⊗ M.obj).X ⟶ (M.obj ⊗ N.obj).X :=
  Mod.tensorDesc ((β_ M.obj.X N.obj.X).inv ≫ Mod.tensorπ M.obj N.obj)
    (local_braiding_inv_tensorπ_condition M.property)

/-- The braiding isomorphism `M ⊗_A N ≅ N ⊗_A M` in `Mod C A` for local modules. -/
noncomputable def localBraidingIso (M N : LocalMod A) : M.obj ⊗ N.obj ≅ N.obj ⊗ M.obj := by
  have h1 : (localBraidingHom M N).hom ≫ localBraidingInvC M N = 𝟙 (M.obj ⊗ N.obj).X := by
    apply Mod.tensor_hom_ext
    simp [localBraidingHom, localBraidingInvC]
  have h2 : localBraidingInvC M N ≫ (localBraidingHom M N).hom = 𝟙 (N.obj ⊗ M.obj).X := by
    apply Mod.tensor_hom_ext
    simp [localBraidingHom, localBraidingInvC]
  have _ : IsIso ((Mod.forget (D := C) A).map (localBraidingHom M N)) :=
    ⟨⟨localBraidingInvC M N, h1, h2⟩⟩
  have _ : IsIso (localBraidingHom M N) := isIso_of_reflects_iso _ (Mod.forget (D := C) A)
  exact asIso (localBraidingHom M N)

@[reassoc (attr := simp)]
theorem tensorπ_localBraidingIso_hom_hom (M N : LocalMod A) :
    Mod.tensorπ M.obj N.obj ≫ (localBraidingIso M N).hom.hom =
      (β_ M.obj.X N.obj.X).hom ≫ Mod.tensorπ N.obj M.obj :=
  Mod.tensorπ_tensorDesc _ _

@[reassoc (attr := simp)]
theorem tensorπ_localBraidingIso_inv_hom (M N : LocalMod A) :
    Mod.tensorπ N.obj M.obj ≫ (localBraidingIso M N).inv.hom =
      (β_ M.obj.X N.obj.X).inv ≫ Mod.tensorπ M.obj N.obj := by
  have _ : IsIso (localBraidingIso M N).hom.hom :=
    ((Mod.forget (D := C) A).mapIso (localBraidingIso M N)).isIso_hom
  have h : (localBraidingIso M N).inv.hom = localBraidingInvC M N := by
    rw [← cancel_epi (localBraidingIso M N).hom.hom, ← Mod.comp_hom',
      Iso.hom_inv_id, Mod.id_hom']
    apply Mod.tensor_hom_ext
    simp [localBraidingIso, localBraidingHom, localBraidingInvC]
  rw [h]
  exact Mod.tensorπ_tensorDesc _ _

/-- Braided monoidal category structure on `LocalMod A`. -/
noncomputable scoped instance localModBraidedCategory : BraidedCategory (LocalMod A) where
  braiding M N := (isLocal A).isoMk (localBraidingIso M N)
  braiding_naturality_right M N N' g := by
    apply ObjectProperty.hom_ext; apply Mod.hom_ext; apply Mod.tensor_hom_ext
    simp
  braiding_naturality_left f N := by
    apply ObjectProperty.hom_ext; apply Mod.hom_ext; apply Mod.tensor_hom_ext
    simp
  hexagon_forward M N P := by
    apply ObjectProperty.hom_ext; apply Mod.hom_ext
    have _ : Epi (Mod.tensorπ M.obj N.obj ▷ P.obj.X) :=
      Functor.map_epi (MonoidalCategory.tensorRight _) _
    rw [← cancel_epi
      (Mod.tensorπ M.obj N.obj ▷ P.obj.X ≫ Mod.tensorπ (M.obj ⊗ N.obj) P.obj)]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Mod.comp_hom', Category.assoc]
    change Mod.tensorπ M.obj N.obj ▷ P.obj.X ≫ Mod.tensorπ (M.obj ⊗ N.obj) P.obj ≫
        (α_ M.obj N.obj P.obj).hom.hom ≫ (localBraidingIso M (N ⊗ P)).hom.hom ≫
        (α_ N.obj P.obj M.obj).hom.hom =
      Mod.tensorπ M.obj N.obj ▷ P.obj.X ≫ Mod.tensorπ (M.obj ⊗ N.obj) P.obj ≫
        ((localBraidingIso M N).hom ▷ P.obj).hom ≫ (α_ N.obj M.obj P.obj).hom.hom ≫
        (N.obj ◁ (localBraidingIso M P).hom).hom
    have hMNP : Mod.tensorπ M.obj (N.obj ⊗ P.obj) ≫ (localBraidingIso M (N ⊗ P)).hom.hom =
        (β_ M.obj.X (N.obj ⊗ P.obj).X).hom ≫ Mod.tensorπ (N.obj ⊗ P.obj) M.obj :=
      tensorπ_localBraidingIso_hom_hom M (N ⊗ P)
    rw [Mod.tensorπ_associator_hom_hom_assoc, reassoc_of% hMNP,
      braiding_naturality_right_assoc, Mod.tensorπ_associator_hom_hom]
    rw [Mod.tensorπ_whiskerRight_hom_assoc, ← comp_whiskerRight_assoc,
      tensorπ_localBraidingIso_hom_hom, comp_whiskerRight_assoc,
      Mod.tensorπ_associator_hom_hom_assoc, Mod.tensorπ_whiskerLeft_hom,
      ← whiskerLeft_comp_assoc, tensorπ_localBraidingIso_hom_hom, whiskerLeft_comp_assoc]
    rw [reassoc_of% (hexagon_forward M.obj.X N.obj.X P.obj.X)]
  hexagon_reverse M N P := by
    apply ObjectProperty.hom_ext; apply Mod.hom_ext
    have _ : Epi (M.obj.X ◁ Mod.tensorπ N.obj P.obj) :=
      Functor.map_epi (tensorLeft _) _
    rw [← cancel_epi
      (M.obj.X ◁ Mod.tensorπ N.obj P.obj ≫ Mod.tensorπ M.obj (N.obj ⊗ P.obj))]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Mod.comp_hom', Category.assoc]
    change M.obj.X ◁ Mod.tensorπ N.obj P.obj ≫ Mod.tensorπ M.obj (N.obj ⊗ P.obj) ≫
        (α_ M.obj N.obj P.obj).inv.hom ≫ (localBraidingIso (M ⊗ N) P).hom.hom ≫
        (α_ P.obj M.obj N.obj).inv.hom =
      M.obj.X ◁ Mod.tensorπ N.obj P.obj ≫ Mod.tensorπ M.obj (N.obj ⊗ P.obj) ≫
        (M.obj ◁ (localBraidingIso N P).hom).hom ≫ (α_ M.obj P.obj N.obj).inv.hom ≫
        ((localBraidingIso M P).hom ▷ N.obj).hom
    have hMNP : Mod.tensorπ (M.obj ⊗ N.obj) P.obj ≫ (localBraidingIso (M ⊗ N) P).hom.hom =
        (β_ (M.obj ⊗ N.obj).X P.obj.X).hom ≫ Mod.tensorπ P.obj (M.obj ⊗ N.obj) :=
      tensorπ_localBraidingIso_hom_hom (M ⊗ N) P
    rw [Mod.tensorπ_associator_inv_hom_assoc, reassoc_of% hMNP,
      braiding_naturality_left_assoc, Mod.tensorπ_associator_inv_hom]
    rw [Mod.tensorπ_whiskerLeft_hom_assoc, ← whiskerLeft_comp_assoc,
      tensorπ_localBraidingIso_hom_hom, whiskerLeft_comp_assoc,
      Mod.tensorπ_associator_inv_hom_assoc, Mod.tensorπ_whiskerRight_hom,
      ← comp_whiskerRight_assoc, tensorπ_localBraidingIso_hom_hom, comp_whiskerRight_assoc]
    rw [reassoc_of% (hexagon_reverse M.obj.X N.obj.X P.obj.X)]

@[reassoc (attr := simp)]
theorem tensorπ_local_braiding_hom_hom (M N : LocalMod A) :
    Mod.tensorπ M.obj N.obj ≫ (β_ M N).hom.hom.hom =
      (β_ M.obj.X N.obj.X).hom ≫ Mod.tensorπ N.obj M.obj :=
  tensorπ_localBraidingIso_hom_hom M N

@[reassoc (attr := simp)]
theorem tensorπ_local_braiding_inv_hom (M N : LocalMod A) :
    Mod.tensorπ N.obj M.obj ≫ (β_ M N).inv.hom.hom =
      (β_ M.obj.X N.obj.X).inv ≫ Mod.tensorπ M.obj N.obj :=
  tensorπ_localBraidingIso_inv_hom M N

end LocalBraided

end LocalModules

end DyslecticCondensation

end CategoryTheory
