/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.HopfMonad.Basic
public import Mathlib.CategoryTheory.Monoidal.Hopf_
public import TauCeti.CategoryTheory.Monoidal.Mod.Free.Basic

/-!
# Representable Hopf Monads of Hopf Monoids and Modules over a Bimonoid

For any internal monoid `H` in a monoidal category `C`, the free-module adjunction
`TauCeti.freeModAdjunction H : TauCeti.freeMod H ⊣ Mod.forget H` induces the representable monad
`PaperLib.CategoryTheory.Monad.ofMonObj H := (TauCeti.freeModAdjunction H).toMonad` sending
`X ↦ H ⊗ X`:

1. **Bimonad and symmetric bimonad structure on `Monad.ofMonObj H`**:
   when `H` is a bimonoid (`[BimonObj H]`) in a braided monoidal category `C`, the counit `ε[H]` and
   comultiplication `Δ[H]` equip `Monad.ofMonObj H` with an oplax monoidal bimonad structure;
   when `C` is symmetric and `H` is cocommutative (`[IsCommComonObj H]`), `Monad.ofMonObj H` is a
   symmetric bimonad.
2. **Representable Hopf monad of a Hopf monoid**:
   when `H` is a Hopf monoid (`[HopfObj H]`) in a braided monoidal category `C`,
   `Monad.ofMonObjLeftFusionInv H A B` gives an explicit two-sided inverse to
   `(Monad.ofMonObj H).leftFusion A B` built from `Δ[H]`, `𝒮[H]`, and `μ[H]`;
   when `C` is symmetric and `H` is cocommutative (`[IsCommComonObj H]`), this equips
   `Monad.ofMonObj H` with Hopf monad (`Monad.instIsHopfMonadOfMonObj`) and symmetric Hopf monad
   (`Monad.instIsSymmetricHopfMonadOfMonObj`) structures.
3. **Equivalence with `Mod C H` and transferred symmetric monoidal structure**:
   `Mod.equivAlgebraOfMonObj : Mod C H ≌ Monad.Algebra (Monad.ofMonObj H)` via the comparison
   functor `Monad.comparison (TauCeti.freeModAdjunction H)`, transferring the monoidal, braided, and
   symmetric monoidal structures (`Mod.bimonMonoidalCategory`, `Mod.bimonBraidedCategory`,
   `Mod.bimonSymmetricCategory`, marked `@[instance_reducible] def` so they do not conflict with
   balanced tensor products of modules over commutative monoids).

## Main definitions

* `PaperLib.CategoryTheory.Monad.ofMonObj`,
  `PaperLib.CategoryTheory.Monad.instOplaxMonoidalOfMonObj`,
  `PaperLib.CategoryTheory.Monad.ofMonObjLeftFusionInv`.
* `PaperLib.CategoryTheory.Mod.algebraOfMonObjToMod`,
  `PaperLib.CategoryTheory.Mod.equivAlgebraOfMonObj`,
  `PaperLib.CategoryTheory.Mod.toAlgebraOfMonObj`,
  `PaperLib.CategoryTheory.Mod.bimonTensorModObj`, `PaperLib.CategoryTheory.Mod.bimonUnitModObj`,
  `PaperLib.CategoryTheory.Mod.bimonTensorObj`, `PaperLib.CategoryTheory.Mod.bimonTensorUnit`,
  `PaperLib.CategoryTheory.Mod.bimonMonoidalCategoryStruct`,
  `PaperLib.CategoryTheory.Mod.bimonMonoidalCategory`,
  `PaperLib.CategoryTheory.Mod.bimonMonoidalForget`,
  `PaperLib.CategoryTheory.Mod.bimonBraidedCategory`,
  `PaperLib.CategoryTheory.Mod.bimonBraidedForget`,
  `PaperLib.CategoryTheory.Mod.bimonSymmetricCategory`,
  `PaperLib.CategoryTheory.Mod.bimonBraidedComparison`.

## Main results

* `PaperLib.CategoryTheory.Monad.instIsBimonadOfMonObj`,
  `PaperLib.CategoryTheory.Monad.instOplaxBraidedOfMonObj`,
  `PaperLib.CategoryTheory.Monad.instIsSymmetricBimonadOfMonObj`: bimonad and symmetric bimonad
  structures on `Monad.ofMonObj H`.
* `PaperLib.CategoryTheory.Monad.ofMonObj_leftFusion_comp_inv`,
  `PaperLib.CategoryTheory.Monad.ofMonObj_inv_comp_leftFusion`,
  `PaperLib.CategoryTheory.Monad.instIsIsoLeftFusionOfMonObj`,
  `PaperLib.CategoryTheory.Monad.instIsHopfMonadOfMonObj`,
  `PaperLib.CategoryTheory.Monad.instIsSymmetricHopfMonadOfMonObj`: two-sided antipode inverse of
  the left fusion operator (in any braided category) and, for cocommutative `H` in a symmetric
  category, the Hopf monad and symmetric Hopf monad structures on `Monad.ofMonObj H`.
* `PaperLib.CategoryTheory.Monad.isEquivalence_comparison_freeModAdjunction`,
  `PaperLib.CategoryTheory.Mod.equivAlgebraOfMonObj_functor_comp_forget`,
  `PaperLib.CategoryTheory.Mod.equivAlgebraOfMonObj_inverse_comp_forget`: monadicity of
  `Mod.forget H` and strict compatibility with forgetful functors.

## References

* I. Moerdijk, *Monads on tensor categories*, J. Pure Appl. Algebra **168** (2002), 189–208,
  `doi:10.1016/S0022-4049(01)00096-2`.
* A. Bruguières and A. Virelizier, *Hopf monads*, Adv. Math. **215** (2007), 679–733,
  `doi:10.1016/j.aim.2007.04.011`.
* A. Bruguières, S. Lack, and A. Virelizier, *Hopf monads on monoidal categories*,
  Adv. Math. **227** (2011), 745–800, `doi:10.1016/j.aim.2011.02.008`.
* V. Turaev and A. Virelizier, *Monoidal Categories and Topological Field Theory*,
  Progress in Mathematics **322**, Birkhäuser, Cham, 2017,
  `doi:10.1007/978-3-319-49834-8`.
-/

public section

universe v₁ u₁

open CategoryTheory
open CategoryTheory.Category CategoryTheory.Functor CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.Functor.OplaxMonoidal

namespace PaperLib.CategoryTheory

section RepresentableHopfMonad

section MonadOfMonObj

open scoped MonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (H : C) [MonObj H]

/-- The monad `H ⊗ -` on `C` induced by the free-module adjunction of an internal monoid `H`. -/
@[expose]
def Monad.ofMonObj : CategoryTheory.Monad C :=
  (TauCeti.freeModAdjunction H).toMonad

/-- Definitional unfolding of `Monad.ofMonObj`. -/
lemma Monad.ofMonObj_def : Monad.ofMonObj H = (TauCeti.freeModAdjunction H).toMonad := rfl

/-- Underlying object action of `Monad.ofMonObj H`. -/
lemma Monad.ofMonObj_obj (X : C) : (Monad.ofMonObj H).obj X = H ⊗ X := rfl

/-- Underlying morphism action of `Monad.ofMonObj H`. -/
lemma Monad.ofMonObj_map {X Y : C} (f : X ⟶ Y) :
    (Monad.ofMonObj H).map f = H ◁ f := rfl

/-- Explicit formula for the unit `(Monad.ofMonObj H).η.app X`. -/
lemma Monad.ofMonObj_η_app (X : C) :
    (Monad.ofMonObj H).η.app X = (λ_ X).inv ≫ η[H] ▷ X := by
  dsimp only [Monad.ofMonObj]
  rw [Adjunction.toMonad_η, TauCeti.freeModAdjunction_unit_app, TauCeti.freeModι_def]

/-- Explicit formula for the counit evaluation on an `H`-module `M`. -/
lemma Mod.forget_map_freeModAdjunction_counit (M : Mod C H) :
    (Mod.forget (D := C) H).map ((TauCeti.freeModAdjunction H).counit.app M) = γ[H, M.X] := by
  have hc : ((TauCeti.freeModAdjunction H).counit.app M).hom =
      (TauCeti.freeModDesc H M (𝟙 M.X)).hom :=
    congrArg Mod.Hom.hom (TauCeti.freeModAdjunction_counit_app H M)
  exact hc.trans (by
    rw [TauCeti.freeModDesc_hom, MonoidalCategory.whiskerLeft_id, Category.id_comp])

/-- Explicit formula for the multiplication `(Monad.ofMonObj H).μ.app X`. -/
lemma Monad.ofMonObj_μ_app (X : C) :
    (Monad.ofMonObj H).μ.app X = (α_ H H X).inv ≫ μ[H] ▷ X := by
  dsimp only [Monad.ofMonObj]
  rw [Adjunction.toMonad_μ]
  change (Mod.forget (D := C) H).map
      ((TauCeti.freeModAdjunction H).counit.app ((TauCeti.freeMod H).obj X)) = _
  rw [Mod.forget_map_freeModAdjunction_counit, TauCeti.freeMod_smul]

end MonadOfMonObj

section OplaxAndBimonadOfBimonObj

open scoped MonObj ComonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

@[reassoc]
private lemma tensorμ_four_factor_coherence (X₁ X₂ X₃ X₄ Y₁ Y₂ : C) :
    (tensorμ X₁ X₂ X₃ X₄ ▷ (Y₁ ⊗ Y₂)) ≫ tensorμ (X₁ ⊗ X₃) (X₂ ⊗ X₄) Y₁ Y₂ =
      (α_ (X₁ ⊗ X₂) (X₃ ⊗ X₄) (Y₁ ⊗ Y₂)).hom ≫
        ((X₁ ⊗ X₂) ◁ tensorμ X₃ X₄ Y₁ Y₂) ≫
          tensorμ X₁ X₂ (X₃ ⊗ Y₁) (X₄ ⊗ Y₂) ≫
            ((α_ X₁ X₃ Y₁).inv ⊗ₘ (α_ X₂ X₄ Y₂).inv) := by
  rw [← cancel_mono ((α_ X₁ X₃ Y₁).hom ⊗ₘ (α_ X₂ X₄ Y₂).hom)]
  simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id,
    Category.comp_id, tensor_associativity]

variable (H : C) [BimonObj H]

/-- Canonical oplax monoidal structure on `(Monad.ofMonObj H : C ⥤ C)` induced by the counit and
comultiplication of a bimonoid `H` in a braided category `C`. -/
instance Monad.instOplaxMonoidalOfMonObj :
    ((Monad.ofMonObj H : CategoryTheory.Monad C) : C ⥤ C).OplaxMonoidal where
  «η» := (ρ_ H).hom ≫ ε[H]
  δ A B := Δ[H] ▷ (A ⊗ B) ≫ tensorμ H H A B
  δ_natural_left f X' := by
    change (Δ[H] ▷ (_ ⊗ X') ≫ tensorμ H H _ X') ≫ (H ◁ f) ▷ (H ⊗ X') =
      H ◁ (f ▷ X') ≫ Δ[H] ▷ (_ ⊗ X') ≫ tensorμ H H _ X'
    have hnat : tensorμ H H _ X' ≫ (H ◁ f) ▷ (H ⊗ X') =
        (H ⊗ H) ◁ (f ▷ X') ≫ tensorμ H H _ X' := by
      simpa only [tensorHom_id, MonoidalCategory.whiskerLeft_id] using
        (tensorμ_natural_right H H f (𝟙 X')).symm
    rw [Category.assoc, hnat, whisker_exchange_assoc]
  δ_natural_right X' g := by
    change (Δ[H] ▷ (X' ⊗ _) ≫ tensorμ H H X' _) ≫ (H ⊗ X') ◁ (H ◁ g) =
      H ◁ (X' ◁ g) ≫ Δ[H] ▷ (X' ⊗ _) ≫ tensorμ H H X' _
    have hnat : tensorμ H H X' _ ≫ (H ⊗ X') ◁ (H ◁ g) =
        (H ⊗ H) ◁ (X' ◁ g) ≫ tensorμ H H X' _ := by
      simpa only [id_tensorHom, MonoidalCategory.whiskerLeft_id] using
        (tensorμ_natural_right H H (𝟙 X') g).symm
    rw [Category.assoc, hnat, whisker_exchange_assoc]
  oplax_associativity X Y Z := by
    change (Δ[H] ▷ ((X ⊗ Y) ⊗ Z) ≫ tensorμ H H (X ⊗ Y) Z) ≫
        (Δ[H] ▷ (X ⊗ Y) ≫ tensorμ H H X Y) ▷ (H ⊗ Z) ≫ (α_ (H ⊗ X) (H ⊗ Y) (H ⊗ Z)).hom =
      H ◁ (α_ X Y Z).hom ≫ (Δ[H] ▷ (X ⊗ (Y ⊗ Z)) ≫ tensorμ H H X (Y ⊗ Z)) ≫
        (H ⊗ X) ◁ (Δ[H] ▷ (Y ⊗ Z) ≫ tensorμ H H Y Z)
    have hl : tensorμ H H (X ⊗ Y) Z ≫ (Δ[H] ▷ (X ⊗ Y) ▷ (H ⊗ Z)) =
        (Δ[H] ▷ H ▷ ((X ⊗ Y) ⊗ Z)) ≫ tensorμ (H ⊗ H) H (X ⊗ Y) Z := by
      simpa only [tensorHom_id, id_whiskerRight] using
        (tensorμ_natural_left Δ[H] (𝟙 H) (X ⊗ Y) Z).symm
    have hr : tensorμ H H X (Y ⊗ Z) ≫ ((H ⊗ X) ◁ (Δ[H] ▷ (Y ⊗ Z))) =
        ((H ◁ Δ[H]) ▷ (X ⊗ (Y ⊗ Z))) ≫ tensorμ H (H ⊗ H) X (Y ⊗ Z) := by
      simpa only [id_tensorHom, id_whiskerRight] using
        (tensorμ_natural_left (𝟙 H) Δ[H] X (Y ⊗ Z)).symm
    rw [comp_whiskerRight, Category.assoc, Category.assoc, reassoc_of% hl, associator_monoidal,
      ← comp_whiskerRight_assoc, tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc,
      Category.assoc, ← ComonObj.comul_assoc, comp_whiskerRight_assoc, ← whisker_exchange_assoc,
      ← reassoc_of% hr, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc]
  oplax_left_unitality X := by
    change (λ_ (H ⊗ X)).inv =
      H ◁ (λ_ X).inv ≫ (Δ[H] ▷ (𝟙_ C ⊗ X) ≫ tensorμ H H (𝟙_ C) X) ≫
        ((ρ_ H).hom ≫ ε[H]) ▷ (H ⊗ X)
    have h1 : (ρ_ H).hom ≫ ε[H] = (ε[H] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
      rw [← rightUnitor_naturality, unitors_equal]
    have h2 : tensorμ H H (𝟙_ C) X ≫ ((ε[H] ▷ 𝟙_ C) ▷ (H ⊗ X)) =
        ((ε[H] ▷ H) ▷ (𝟙_ C ⊗ X)) ≫ tensorμ (𝟙_ C) H (𝟙_ C) X := by
      simpa only [tensorHom_id, id_whiskerRight] using
        (tensorμ_natural_left ε[H] (𝟙 H) (𝟙_ C) X).symm
    rw [h1, comp_whiskerRight, Category.assoc, reassoc_of% h2,
      ← comp_whiskerRight_assoc, ComonObj.counit_comul, whisker_exchange_assoc,
      ← tensorHom_def_assoc, ← cancel_mono (λ_ (H ⊗ X)).hom, Iso.inv_hom_id,
      Category.assoc, Category.assoc, ← leftUnitor_monoidal, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id]
  oplax_right_unitality X := by
    change (ρ_ (H ⊗ X)).inv =
      H ◁ (ρ_ X).inv ≫ (Δ[H] ▷ (X ⊗ 𝟙_ C) ≫ tensorμ H H X (𝟙_ C)) ≫
        (H ⊗ X) ◁ ((ρ_ H).hom ≫ ε[H])
    have h1 : (ρ_ H).hom ≫ ε[H] = (ε[H] ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
      rw [← rightUnitor_naturality, unitors_equal]
    have h2 : tensorμ H H X (𝟙_ C) ≫ ((H ⊗ X) ◁ (ε[H] ▷ 𝟙_ C)) =
        ((H ◁ ε[H]) ▷ (X ⊗ 𝟙_ C)) ≫ tensorμ H (𝟙_ C) X (𝟙_ C) := by
      simpa only [id_tensorHom, id_whiskerRight] using
        (tensorμ_natural_left (𝟙 H) ε[H] X (𝟙_ C)).symm
    rw [h1, MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h2,
      ← comp_whiskerRight_assoc, ComonObj.comul_counit, whisker_exchange_assoc,
      ← tensorHom_def_assoc, ← cancel_mono (ρ_ (H ⊗ X)).hom, Iso.inv_hom_id,
      Category.assoc, Category.assoc, ← rightUnitor_monoidal, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id]

/-- Explicit counit of the oplax monoidal structure on `Monad.ofMonObj H`. -/
lemma Monad.ofMonObj_oplax_η :
    OplaxMonoidal.η (Monad.ofMonObj H : C ⥤ C) = (ρ_ H).hom ≫ ε[H] := rfl

/-- Explicit comultiplicator of the oplax monoidal structure on `Monad.ofMonObj H`. -/
lemma Monad.ofMonObj_oplax_δ (A B : C) :
    OplaxMonoidal.δ (Monad.ofMonObj H : C ⥤ C) A B = Δ[H] ▷ (A ⊗ B) ≫ tensorμ H H A B := rfl

/-- For any bimonoid `H` in a braided category `C`, `Monad.ofMonObj H` is a bimonad. -/
instance Monad.instIsBimonadOfMonObj : (Monad.ofMonObj H).IsBimonad where
  isOplaxMonoidal_η :=
    { counit := by
        have h : ((λ_ (𝟙_ C)).inv ≫ η[H] ▷ 𝟙_ C) ≫ (ρ_ H).hom ≫ ε[H] = 𝟙 (𝟙_ C) := by
          rw [Category.assoc, rightUnitor_naturality_assoc, BimonObj.one_counit]
          monoidal_coherence
        exact (congrArg (· ≫ (ρ_ H).hom ≫ ε[H]) (Monad.ofMonObj_η_app H (𝟙_ C))).trans h
      comul X Y := by
        have hl : (λ_ (X ⊗ Y)).inv ≫ (λ_ (𝟙_ C)).inv ▷ (X ⊗ Y) ≫
            tensorμ (𝟙_ C) (𝟙_ C) X Y = (λ_ X).inv ⊗ₘ (λ_ Y).inv := by
          rw [← cancel_mono ((λ_ X).hom ⊗ₘ (λ_ Y).hom), tensorHom_comp_tensorHom,
            Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, Category.assoc, Category.assoc,
            ← tensor_left_unitality, Iso.inv_hom_id]
        have h : ((λ_ (X ⊗ Y)).inv ≫ η[H] ▷ (X ⊗ Y)) ≫ Δ[H] ▷ (X ⊗ Y) ≫ tensorμ H H X Y =
            𝟙 (X ⊗ Y) ≫ (((λ_ X).inv ≫ η[H] ▷ X) ⊗ₘ ((λ_ Y).inv ≫ η[H] ▷ Y)) := by
          rw [Category.id_comp, Category.assoc, ← comp_whiskerRight_assoc, BimonObj.one_comul,
            MonObj.tensorObj.one_def (M := H) (N := H), comp_whiskerRight_assoc,
            tensorμ_natural_left, reassoc_of% hl, tensorHom_comp_tensorHom]
        have hL := congrArg (· ≫ Δ[H] ▷ (X ⊗ Y) ≫ tensorμ H H X Y)
          (Monad.ofMonObj_η_app H (X ⊗ Y))
        have hR := congrArg (𝟙 (X ⊗ Y) ≫ ·)
          (congrArg₂ (· ⊗ₘ ·) (Monad.ofMonObj_η_app H X) (Monad.ofMonObj_η_app H Y))
        exact hL.trans (h.trans hR.symm) }
  isOplaxMonoidal_μ :=
    { counit := by
        have h : ((α_ H H (𝟙_ C)).inv ≫ μ[H] ▷ 𝟙_ C) ≫ (ρ_ H).hom ≫ ε[H] =
            H ◁ ((ρ_ H).hom ≫ ε[H]) ≫ (ρ_ H).hom ≫ ε[H] := by
          rw [Category.assoc, rightUnitor_naturality_assoc, BimonObj.mul_counit,
            Comon.tensorObj_counit H H, tensorHom_def']
          monoidal
        exact (congrArg (· ≫ (ρ_ H).hom ≫ ε[H]) (Monad.ofMonObj_μ_app H (𝟙_ C))).trans h
      comul X Y := by
        have hLHS_mul :
            ((μ[H] ⊗ₘ μ[H]) ▷ (X ⊗ Y)) ≫ tensorμ H H X Y =
              tensorμ (H ⊗ H) (H ⊗ H) X Y ≫ (μ[H] ▷ X ⊗ₘ μ[H] ▷ Y) := by
          simpa only [tensorHom_id] using tensorμ_natural_left μ[H] μ[H] X Y
        have hδ_split :
            H ◁ (Δ[H] ▷ (X ⊗ Y)) ≫ Δ[H] ▷ ((H ⊗ H) ⊗ (X ⊗ Y)) =
              (α_ H H (X ⊗ Y)).inv ≫ ((Δ[H] ⊗ₘ Δ[H]) ▷ (X ⊗ Y)) ≫
                (α_ (H ⊗ H) (H ⊗ H) (X ⊗ Y)).hom := by
          rw [tensorHom_def', comp_whiskerRight, Category.assoc,
            ← associator_inv_naturality_middle_assoc, associator_naturality_left,
            Iso.inv_hom_id_assoc]
        have hRHS_nat :
            (H ◁ tensorμ H H X Y) ≫ Δ[H] ▷ ((H ⊗ X) ⊗ (H ⊗ Y)) =
              Δ[H] ▷ ((H ⊗ H) ⊗ (X ⊗ Y)) ≫ (H ⊗ H) ◁ tensorμ H H X Y := by
          rw [whisker_exchange]
        have h :
            ((α_ H H (X ⊗ Y)).inv ≫ μ[H] ▷ (X ⊗ Y)) ≫ Δ[H] ▷ (X ⊗ Y) ≫ tensorμ H H X Y =
              (H ◁ (Δ[H] ▷ (X ⊗ Y) ≫ tensorμ H H X Y) ≫
                Δ[H] ▷ ((H ⊗ X) ⊗ (H ⊗ Y)) ≫ tensorμ H H (H ⊗ X) (H ⊗ Y)) ≫
                (((α_ H H X).inv ≫ μ[H] ▷ X) ⊗ₘ ((α_ H H Y).inv ≫ μ[H] ▷ Y)) := by
          rw [Category.assoc, ← comp_whiskerRight_assoc, BimonObj.mul_comul]
          simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [hLHS_mul, reassoc_of% hRHS_nat, reassoc_of% hδ_split,
            tensorμ_four_factor_coherence_assoc H H H H X Y, tensorHom_comp_tensorHom]
        have hL := congrArg (· ≫ Δ[H] ▷ (X ⊗ Y) ≫ tensorμ H H X Y)
          (Monad.ofMonObj_μ_app H (X ⊗ Y))
        have hR := congrArg
          ((H ◁ (Δ[H] ▷ (X ⊗ Y) ≫ tensorμ H H X Y) ≫
            Δ[H] ▷ ((H ⊗ X) ⊗ (H ⊗ Y)) ≫ tensorμ H H (H ⊗ X) (H ⊗ Y)) ≫ ·)
          (congrArg₂ (· ⊗ₘ ·) (Monad.ofMonObj_μ_app H X) (Monad.ofMonObj_μ_app H Y))
        exact hL.trans (h.trans hR.symm) }

end OplaxAndBimonadOfBimonObj

section SymmetricOfCommComon

open scoped ComonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

private lemma tensorμ_comp_braiding (X₁ X₂ Y₁ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ (β_ (X₁ ⊗ Y₁) (X₂ ⊗ Y₂)).hom =
      ((β_ X₁ X₂).hom ⊗ₘ (β_ Y₁ Y₂).hom) ≫ tensorμ X₂ X₁ Y₂ Y₁ := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding Y₁ X₂, tensorHom_def]

variable (H : C) [BimonObj H] [IsCommComonObj H]

/-- For a cocommutative bimonoid `H` in a symmetric monoidal category, `(Monad.ofMonObj H : C ⥤ C)`
is oplax braided. -/
instance Monad.instOplaxBraidedOfMonObj :
    ((Monad.ofMonObj H : CategoryTheory.Monad C) : C ⥤ C).OplaxBraided where
  braided X Y := by
    change H ◁ (β_ X Y).hom ≫ Δ[H] ▷ (Y ⊗ X) ≫ tensorμ H H Y X =
      (Δ[H] ▷ (X ⊗ Y) ≫ tensorμ H H X Y) ≫ (β_ (H ⊗ X) (H ⊗ Y)).hom
    rw [Category.assoc, tensorμ_comp_braiding, tensorHom_def, Category.assoc,
      ← comp_whiskerRight_assoc, IsCommComonObj.comul_comm, ← whisker_exchange_assoc]

/-- For a cocommutative bimonoid `H` in a symmetric monoidal category, `Monad.ofMonObj H` is a
symmetric bimonad. -/
instance Monad.instIsSymmetricBimonadOfMonObj :
    (Monad.ofMonObj H).IsSymmetricBimonad where

end SymmetricOfCommComon

section HopfMonoidRepresentable

open scoped MonObj ComonObj HopfObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- Explicit candidate inverse `(H ⊗ A) ⊗ (H ⊗ B) ⟶ H ⊗ (A ⊗ (H ⊗ B))` to the left fusion
operator of `Monad.ofMonObj H` for a Hopf monoid `H`, defined using `Δ[H]`, `𝒮[H]`, and `μ[H]`. -/
@[expose]
def Monad.ofMonObjLeftFusionInv (H : C) [HopfObj H] (A B : C) :
    (H ⊗ A) ⊗ (H ⊗ B) ⟶ H ⊗ (A ⊗ (H ⊗ B)) :=
  (Δ[H] ▷ A) ▷ (H ⊗ B) ≫ (α_ H H A).hom ▷ (H ⊗ B) ≫ (α_ H (H ⊗ A) (H ⊗ B)).hom ≫
    H ◁ ((β_ H A).hom ▷ (H ⊗ B)) ≫ H ◁ (α_ A H (H ⊗ B)).hom ≫
      H ◁ (A ◁ ((α_ H H B).inv ≫ (𝒮[H] ▷ H ≫ μ[H]) ▷ B))

/-- Definitional unfolding of `Monad.ofMonObjLeftFusionInv`. -/
lemma Monad.ofMonObjLeftFusionInv_def (H : C) [HopfObj H] (A B : C) :
    Monad.ofMonObjLeftFusionInv H A B =
      (Δ[H] ▷ A) ▷ (H ⊗ B) ≫ (α_ H H A).hom ▷ (H ⊗ B) ≫ (α_ H (H ⊗ A) (H ⊗ B)).hom ≫
        H ◁ ((β_ H A).hom ▷ (H ⊗ B)) ≫ H ◁ (α_ A H (H ⊗ B)).hom ≫
          H ◁ (A ◁ ((α_ H H B).inv ≫ (𝒮[H] ▷ H ≫ μ[H]) ▷ B)) := rfl

private lemma ofMonObj_leftFusion_eq (H : C) [HopfObj H] (A B : C) :
    (Monad.ofMonObj H).leftFusion A B =
      Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ (α_ H H (A ⊗ (H ⊗ B))).hom ≫
        H ◁ (α_ H A (H ⊗ B)).inv ≫ H ◁ ((β_ H A).hom ▷ (H ⊗ B)) ≫
          H ◁ (α_ A H (H ⊗ B)).hom ≫ (α_ H A (H ⊗ (H ⊗ B))).inv ≫
            (H ⊗ A) ◁ ((α_ H H B).inv ≫ μ[H] ▷ B) := by
  have hL : (Monad.ofMonObj H).leftFusion A B =
      (Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ tensorμ H H A (H ⊗ B)) ≫
        ((H ⊗ A) ◁ ((α_ H H B).inv ≫ μ[H] ▷ B)) := by
    rw [Monad.leftFusion_def, Monad.ofMonObj_oplax_δ]
    exact congrArg ((Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ tensorμ H H A (H ⊗ B)) ≫ (H ⊗ A) ◁ ·)
      (Monad.ofMonObj_μ_app H B)
  exact hL.trans (by
    dsimp only [tensorμ]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]; rfl)

omit [BraidedCategory C] in
private lemma comul_associator_prefix (H A Z : C) [ComonObj H] :
    (Δ[H] ▷ A) ▷ Z ≫ (α_ H H A).hom ▷ Z ≫ (α_ H (H ⊗ A) Z).hom =
      (α_ H A Z).hom ≫ Δ[H] ▷ (A ⊗ Z) ≫ (α_ H H (A ⊗ Z)).hom ≫ H ◁ (α_ H A Z).inv := by
  symm
  rw [← associator_naturality_left_assoc]
  monoidal

private lemma braid_pair_coherence (H₁ H₂ H₃ A Z : C) :
    (α_ (H₁ ⊗ H₂) H₃ (A ⊗ Z)).hom ≫
        (H₁ ⊗ H₂) ◁ ((α_ H₃ A Z).inv ≫ (β_ H₃ A).hom ▷ Z ≫ (α_ A H₃ Z).hom) ≫
        (α_ (H₁ ⊗ H₂) A (H₃ ⊗ Z)).inv ≫
        (α_ H₁ H₂ A).hom ▷ (H₃ ⊗ Z) ≫ (α_ H₁ (H₂ ⊗ A) (H₃ ⊗ Z)).hom ≫
        H₁ ◁ ((β_ H₂ A).hom ▷ (H₃ ⊗ Z) ≫ (α_ A H₂ (H₃ ⊗ Z)).hom) =
      (α_ H₁ H₂ H₃).hom ▷ (A ⊗ Z) ≫ (α_ H₁ (H₂ ⊗ H₃) (A ⊗ Z)).hom ≫
        H₁ ◁ ((α_ (H₂ ⊗ H₃) A Z).inv ≫ (β_ (H₂ ⊗ H₃) A).hom ▷ Z ≫
          (α_ A (H₂ ⊗ H₃) Z).hom ≫ A ◁ (α_ H₂ H₃ Z).hom) := by
  rw [braiding_tensor_left_hom]
  calc
    _ = 𝟙 _ ⊗≫ H₁ ◁ (H₂ ◁ (β_ H₃ A).hom ▷ Z) ⊗≫ H₁ ◁ ((β_ H₂ A).hom ▷ (H₃ ⊗ Z)) ⊗≫ 𝟙 _ := by
      simp only [tensor_whiskerLeft]
      monoidal
    _ = _ := by
      simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
      monoidal

private lemma comul_cross_comul_cross (H A Z : C) [ComonObj H] :
    Δ[H] ▷ (A ⊗ Z) ≫ (α_ H H (A ⊗ Z)).hom ≫
        H ◁ ((α_ H A Z).inv ≫ (β_ H A).hom ▷ Z ≫ (α_ A H Z).hom) ≫
        (α_ H A (H ⊗ Z)).inv ≫ (Δ[H] ▷ A) ▷ (H ⊗ Z) ≫
        (α_ H H A).hom ▷ (H ⊗ Z) ≫ (α_ H (H ⊗ A) (H ⊗ Z)).hom ≫
        H ◁ ((β_ H A).hom ▷ (H ⊗ Z) ≫ (α_ A H (H ⊗ Z)).hom) =
      Δ[H] ▷ (A ⊗ Z) ≫ (α_ H H (A ⊗ Z)).hom ≫ H ◁ (Δ[H] ▷ (A ⊗ Z)) ≫
        H ◁ ((α_ (H ⊗ H) A Z).inv ≫ (β_ (H ⊗ H) A).hom ▷ Z ≫
          (α_ A (H ⊗ H) Z).hom ≫ A ◁ (α_ H H Z).hom) := by
  have hslide1 :
      (α_ H A (H ⊗ Z)).inv ≫ (Δ[H] ▷ A) ▷ (H ⊗ Z) ≫
          (α_ H H A).hom ▷ (H ⊗ Z) ≫ (α_ H (H ⊗ A) (H ⊗ Z)).hom =
        Δ[H] ▷ (A ⊗ (H ⊗ Z)) ≫ (α_ (H ⊗ H) A (H ⊗ Z)).inv ≫
          (α_ H H A).hom ▷ (H ⊗ Z) ≫ (α_ H (H ⊗ A) (H ⊗ Z)).hom := by
    rw [associator_inv_naturality_left_assoc]
  have hslide2 :
      H ◁ ((α_ H A Z).inv ≫ (β_ H A).hom ▷ Z ≫ (α_ A H Z).hom) ≫
          Δ[H] ▷ (A ⊗ (H ⊗ Z)) =
        Δ[H] ▷ (H ⊗ (A ⊗ Z)) ≫
          (H ⊗ H) ◁ ((α_ H A Z).inv ≫ (β_ H A).hom ▷ Z ≫ (α_ A H Z).hom) := by
    rw [whisker_exchange]
  have hα :
      (α_ H H (A ⊗ Z)).hom ≫ Δ[H] ▷ (H ⊗ (A ⊗ Z)) =
        (Δ[H] ▷ H) ▷ (A ⊗ Z) ≫ (α_ (H ⊗ H) H (A ⊗ Z)).hom := by
    rw [associator_naturality_left]
  calc
    _ = Δ[H] ▷ (A ⊗ Z) ≫ ((α_ H H (A ⊗ Z)).hom ≫ Δ[H] ▷ (H ⊗ (A ⊗ Z))) ≫
        (H ⊗ H) ◁ ((α_ H A Z).inv ≫ (β_ H A).hom ▷ Z ≫ (α_ A H Z).hom) ≫
        (α_ (H ⊗ H) A (H ⊗ Z)).inv ≫
        (α_ H H A).hom ▷ (H ⊗ Z) ≫ (α_ H (H ⊗ A) (H ⊗ Z)).hom ≫
        H ◁ ((β_ H A).hom ▷ (H ⊗ Z) ≫ (α_ A H (H ⊗ Z)).hom) := by
      simp only [Category.assoc] at hslide1 hslide2 ⊢
      rw [reassoc_of% hslide1, reassoc_of% hslide2]
    _ = ((Δ[H] ≫ Δ[H] ▷ H) ▷ (A ⊗ Z)) ≫
        (α_ (H ⊗ H) H (A ⊗ Z)).hom ≫
        (H ⊗ H) ◁ ((α_ H A Z).inv ≫ (β_ H A).hom ▷ Z ≫ (α_ A H Z).hom) ≫
        (α_ (H ⊗ H) A (H ⊗ Z)).inv ≫
        (α_ H H A).hom ▷ (H ⊗ Z) ≫ (α_ H (H ⊗ A) (H ⊗ Z)).hom ≫
        H ◁ ((β_ H A).hom ▷ (H ⊗ Z) ≫ (α_ A H (H ⊗ Z)).hom) := by
      rw [hα, Category.assoc, ← comp_whiskerRight_assoc]
    _ = ((Δ[H] ≫ H ◁ Δ[H] ≫ (α_ H H H).inv) ▷ (A ⊗ Z)) ≫
        (α_ H H H).hom ▷ (A ⊗ Z) ≫ (α_ H (H ⊗ H) (A ⊗ Z)).hom ≫
        H ◁ ((α_ (H ⊗ H) A Z).inv ≫ (β_ (H ⊗ H) A).hom ▷ Z ≫
          (α_ A (H ⊗ H) Z).hom ≫ A ◁ (α_ H H Z).hom) := by
      rw [ComonObj.comul_assoc_flip, braid_pair_coherence]
    _ = _ := by
      simp only [comp_whiskerRight, Category.assoc]
      have hcan : (α_ H H H).inv ▷ (A ⊗ Z) ≫ (α_ H H H).hom ▷ (A ⊗ Z) =
          𝟙 ((H ⊗ H ⊗ H) ⊗ (A ⊗ Z)) := by
        rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
      rw [reassoc_of% hcan, associator_naturality_middle_assoc]

private lemma hopf_braid_collapse (H A B : C) [ComonObj H] [MonObj H]
    {m : H ⊗ H ⟶ H} (hm : Δ[H] ≫ m = ε[H] ≫ η[H]) :
    Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ (α_ H H (A ⊗ (H ⊗ B))).hom ≫
        H ◁ (Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ (α_ (H ⊗ H) A (H ⊗ B)).inv ≫
          (m ▷ A) ▷ (H ⊗ B) ≫ (β_ H A).hom ▷ (H ⊗ B) ≫ (α_ A H (H ⊗ B)).hom ≫
          A ◁ ((α_ H H B).inv ≫ μ[H] ▷ B)) =
      𝟙 (H ⊗ (A ⊗ (H ⊗ B))) := by
  have h1 :
      Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ (α_ (H ⊗ H) A (H ⊗ B)).inv ≫ (m ▷ A) ▷ (H ⊗ B) =
        (α_ H A (H ⊗ B)).inv ≫ ((Δ[H] ≫ m) ▷ A) ▷ (H ⊗ B) := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← comp_whiskerRight]
  have h2 :
      ((ε[H] ≫ η[H]) ▷ A) ▷ (H ⊗ B) ≫ (β_ H A).hom ▷ (H ⊗ B) =
        (ε[H] ▷ A) ▷ (H ⊗ B) ≫ ((β_ (𝟙_ C) A).hom ▷ (H ⊗ B)) ≫ (A ◁ η[H]) ▷ (H ⊗ B) := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight, braiding_naturality_left, comp_whiskerRight]
  have h12 :
      Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ (α_ (H ⊗ H) A (H ⊗ B)).inv ≫
          (m ▷ A) ▷ (H ⊗ B) ≫ (β_ H A).hom ▷ (H ⊗ B) =
        (α_ H A (H ⊗ B)).inv ≫ (ε[H] ▷ A) ▷ (H ⊗ B) ≫
          ((β_ (𝟙_ C) A).hom ▷ (H ⊗ B)) ≫ (A ◁ η[H]) ▷ (H ⊗ B) := by
    simp only [← Category.assoc] at h1 ⊢
    rw [h1, hm]
    simp only [Category.assoc] at h2 ⊢
    rw [h2]
  have h3 :
      Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ (α_ H H (A ⊗ (H ⊗ B))).hom ≫
          H ◁ ((α_ H A (H ⊗ B)).inv ≫ (ε[H] ▷ A) ▷ (H ⊗ B)) =
        (Δ[H] ≫ H ◁ ε[H]) ▷ (A ⊗ (H ⊗ B)) ≫ (α_ H (𝟙_ C) (A ⊗ (H ⊗ B))).hom ≫
          H ◁ (α_ (𝟙_ C) A (H ⊗ B)).inv := by
    rw [← associator_inv_naturality_left, MonoidalCategory.whiskerLeft_comp,
      ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc]
  have h4 :
      H ◁ ((A ◁ η[H]) ▷ (H ⊗ B) ≫ (α_ A H (H ⊗ B)).hom ≫ A ◁ (α_ H H B).inv ≫ A ◁ μ[H] ▷ B) =
        H ◁ ((α_ A (𝟙_ C) (H ⊗ B)).hom ≫ A ◁ ((α_ (𝟙_ C) H B).inv ≫ (λ_ H).hom ▷ B)) := by
    congr 1
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp]
    congr 2
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
  rw [reassoc_of% h12]
  simp only [MonoidalCategory.whiskerLeft_comp]
  slice_lhs 1 4 =>
    rw [← MonoidalCategory.whiskerLeft_comp, h3, ComonObj.comul_counit]
  simp only [Category.assoc, braiding_tensorUnit_left]
  slice_lhs 5 8 =>
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalCategory.whiskerLeft_comp, h4]
  monoidal

private lemma hopf_braid_reduce (H A B : C) [ComonObj H] [MonObj H]
    (m : H ⊗ H ⟶ H) (hm : Δ[H] ≫ m = ε[H] ≫ η[H]) :
    Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ (α_ H H (A ⊗ (H ⊗ B))).hom ≫
        H ◁ ((α_ H A (H ⊗ B)).inv ≫ (β_ H A).hom ▷ (H ⊗ B) ≫ (α_ A H (H ⊗ B)).hom) ≫
        (α_ H A (H ⊗ (H ⊗ B))).inv ≫ (Δ[H] ▷ A) ▷ (H ⊗ (H ⊗ B)) ≫
        (α_ H H A).hom ▷ (H ⊗ (H ⊗ B)) ≫ (α_ H (H ⊗ A) (H ⊗ (H ⊗ B))).hom ≫
        H ◁ ((β_ H A).hom ▷ (H ⊗ (H ⊗ B)) ≫ (α_ A H (H ⊗ (H ⊗ B))).hom) ≫
        H ◁ (A ◁ ((α_ H H (H ⊗ B)).inv ≫ (α_ (H ⊗ H) H B).inv ≫ (m ▷ H ≫ μ[H]) ▷ B)) =
      𝟙 (H ⊗ (A ⊗ (H ⊗ B))) := by
  calc
    _ = Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ (α_ H H (A ⊗ (H ⊗ B))).hom ≫
        H ◁ (Δ[H] ▷ (A ⊗ (H ⊗ B))) ≫
        H ◁ ((α_ (H ⊗ H) A (H ⊗ B)).inv ≫
          (β_ (H ⊗ H) A).hom ▷ (H ⊗ B) ≫ (α_ A (H ⊗ H) (H ⊗ B)).hom ≫
          A ◁ ((α_ (H ⊗ H) H B).inv ≫ (m ▷ H ≫ μ[H]) ▷ B)) := by
      have hcc := comul_cross_comul_cross H A (H ⊗ B)
      rw [reassoc_of% hcc]
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_assoc]
    _ = Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ (α_ H H (A ⊗ (H ⊗ B))).hom ≫
        H ◁ (Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ (α_ (H ⊗ H) A (H ⊗ B)).inv ≫
          (m ▷ A) ▷ (H ⊗ B) ≫ (β_ H A).hom ▷ (H ⊗ B) ≫ (α_ A H (H ⊗ B)).hom ≫
          A ◁ ((α_ H H B).inv ≫ μ[H] ▷ B)) := by
      congr 3
      rw [← MonoidalCategory.whiskerLeft_comp]
      congr 1
      have htail :
          (β_ (H ⊗ H) A).hom ▷ (H ⊗ B) ≫ (α_ A (H ⊗ H) (H ⊗ B)).hom ≫
              A ◁ ((α_ (H ⊗ H) H B).inv ≫ (m ▷ H ≫ μ[H]) ▷ B) =
            (m ▷ A) ▷ (H ⊗ B) ≫ (β_ H A).hom ▷ (H ⊗ B) ≫ (α_ A H (H ⊗ B)).hom ≫
              A ◁ ((α_ H H B).inv ≫ μ[H] ▷ B) := by
        rw [comp_whiskerRight, ← associator_inv_naturality_left_assoc,
          MonoidalCategory.whiskerLeft_comp, ← associator_naturality_middle_assoc,
          ← comp_whiskerRight_assoc, ← braiding_naturality_left, comp_whiskerRight_assoc]
      rw [htail]
    _ = _ := hopf_braid_collapse H A B hm

/-- Right inverse equation `(Monad.ofMonObj H).leftFusion A B ≫ ofMonObjLeftFusionInv H A B = 𝟙`. -/
@[simp, reassoc]
theorem Monad.ofMonObj_leftFusion_comp_inv (H : C) [HopfObj H] (A B : C) :
    (Monad.ofMonObj H).leftFusion A B ≫ Monad.ofMonObjLeftFusionInv H A B =
      𝟙 (H ⊗ (A ⊗ (H ⊗ B))) := by
  have h1 :
      (α_ H A (H ⊗ (H ⊗ B))).inv ≫ (H ⊗ A) ◁ ((α_ H H B).inv ≫ μ[H] ▷ B) ≫
          (Δ[H] ▷ A) ▷ (H ⊗ B) ≫ (α_ H H A).hom ▷ (H ⊗ B) ≫
            (α_ H (H ⊗ A) (H ⊗ B)).hom =
        (α_ H A (H ⊗ (H ⊗ B))).inv ≫ (Δ[H] ▷ A) ▷ (H ⊗ (H ⊗ B)) ≫
          (α_ H H A).hom ▷ (H ⊗ (H ⊗ B)) ≫ (α_ H (H ⊗ A) (H ⊗ (H ⊗ B))).hom ≫
            H ◁ ((H ⊗ A) ◁ ((α_ H H B).inv ≫ μ[H] ▷ B)) := by
    rw [whisker_exchange_assoc, whisker_exchange_assoc, associator_naturality_right]
  have h2 :
      H ◁ ((H ⊗ A) ◁ ((α_ H H B).inv ≫ μ[H] ▷ B)) ≫
          H ◁ ((β_ H A).hom ▷ (H ⊗ B) ≫ (α_ A H (H ⊗ B)).hom) =
        H ◁ ((β_ H A).hom ▷ (H ⊗ (H ⊗ B)) ≫ (α_ A H (H ⊗ (H ⊗ B))).hom) ≫
          H ◁ (A ◁ (H ◁ ((α_ H H B).inv ≫ μ[H] ▷ B))) := by
    simp only [← MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc, associator_naturality_right]
  have h3 :
      H ◁ ((α_ H H B).inv ≫ μ[H] ▷ B) ≫ (α_ H H B).inv ≫ (𝒮[H] ▷ H ≫ μ[H]) ▷ B =
        (α_ H H (H ⊗ B)).inv ≫ (α_ (H ⊗ H) H B).inv ≫
          (((𝒮[H] ▷ H ≫ μ[H]) ▷ H ≫ μ[H]) ▷ B) := by
    have hcore : (α_ H H H).hom ≫ H ◁ μ[H] ≫ 𝒮[H] ▷ H ≫ μ[H] =
        (𝒮[H] ▷ H ≫ μ[H]) ▷ H ≫ μ[H] := by
      rw [whisker_exchange_assoc, ← associator_naturality_left_assoc, ← MonObj.mul_assoc,
        comp_whiskerRight_assoc]
    calc
      H ◁ ((α_ H H B).inv ≫ μ[H] ▷ B) ≫ (α_ H H B).inv ≫ (𝒮[H] ▷ H ≫ μ[H]) ▷ B
      _ = (α_ H H (H ⊗ B)).inv ≫ (α_ (H ⊗ H) H B).inv ≫
          ((α_ H H H).hom ≫ H ◁ μ[H] ≫ 𝒮[H] ▷ H ≫ μ[H]) ▷ B := by
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal
      _ = (α_ H H (H ⊗ B)).inv ≫ (α_ (H ⊗ H) H B).inv ≫
          (((𝒮[H] ▷ H ≫ μ[H]) ▷ H ≫ μ[H]) ▷ B) := by
        rw [hcore]
  have hmain :
      (Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ (α_ H H (A ⊗ (H ⊗ B))).hom ≫
        H ◁ (α_ H A (H ⊗ B)).inv ≫ H ◁ ((β_ H A).hom ▷ (H ⊗ B)) ≫
        H ◁ (α_ A H (H ⊗ B)).hom ≫ (α_ H A (H ⊗ (H ⊗ B))).inv ≫
        (H ⊗ A) ◁ ((α_ H H B).inv ≫ μ[H] ▷ B)) ≫
        Monad.ofMonObjLeftFusionInv H A B = 𝟙 (H ⊗ (A ⊗ (H ⊗ B))) := by
    rw [Monad.ofMonObjLeftFusionInv_def]
    simp only [Category.assoc] at h1 h2 ⊢
    rw [reassoc_of% h1]
    slice_lhs 10 12 =>
      rw [← MonoidalCategory.whiskerLeft_comp (H) ((β_ H A).hom ▷ (H ⊗ B)), h2]
    simp only [Category.assoc]
    slice_lhs 11 12 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, h3]
    have hred := hopf_braid_reduce H A B (𝒮[H] ▷ H ≫ μ[H]) (HopfObj.antipode_left H)
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at hred ⊢
    exact hred
  exact (congrArg (· ≫ Monad.ofMonObjLeftFusionInv H A B)
    (ofMonObj_leftFusion_eq H A B)).trans hmain

/-- Left inverse equation `ofMonObjLeftFusionInv H A B ≫ (Monad.ofMonObj H).leftFusion A B = 𝟙`. -/
@[simp, reassoc]
theorem Monad.ofMonObj_inv_comp_leftFusion (H : C) [HopfObj H] (A B : C) :
    Monad.ofMonObjLeftFusionInv H A B ≫ (Monad.ofMonObj H).leftFusion A B =
      𝟙 ((H ⊗ A) ⊗ (H ⊗ B)) := by
  have hs1 :
      H ◁ (A ◁ ((α_ H H B).inv ≫ (𝒮[H] ▷ H ≫ μ[H]) ▷ B)) ≫
          Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ (α_ H H (A ⊗ (H ⊗ B))).hom =
        Δ[H] ▷ (A ⊗ (H ⊗ (H ⊗ B))) ≫ (α_ H H (A ⊗ (H ⊗ (H ⊗ B)))).hom ≫
          H ◁ (H ◁ (A ◁ ((α_ H H B).inv ≫ (𝒮[H] ▷ H ≫ μ[H]) ▷ B))) := by
    rw [whisker_exchange_assoc, associator_naturality_right]
  have hs2 :
      H ◁ (H ◁ (A ◁ ((α_ H H B).inv ≫ (𝒮[H] ▷ H ≫ μ[H]) ▷ B))) ≫
          H ◁ ((α_ H A (H ⊗ B)).inv ≫ (β_ H A).hom ▷ (H ⊗ B) ≫ (α_ A H (H ⊗ B)).hom) =
        H ◁ ((α_ H A (H ⊗ (H ⊗ B))).inv ≫ (β_ H A).hom ▷ (H ⊗ (H ⊗ B)) ≫
          (α_ A H (H ⊗ (H ⊗ B))).hom) ≫
          H ◁ (A ◁ (H ◁ ((α_ H H B).inv ≫ (𝒮[H] ▷ H ≫ μ[H]) ▷ B))) := by
    simp only [← MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right]
  have hs3_core :
      H ◁ ((α_ H H B).inv ≫ (𝒮[H] ▷ H ≫ μ[H]) ▷ B) ≫ (α_ H H B).inv ≫ μ[H] ▷ B =
        (α_ H H (H ⊗ B)).inv ≫ (α_ (H ⊗ H) H B).inv ≫
          (((H ◁ 𝒮[H] ≫ μ[H]) ▷ H ≫ μ[H]) ▷ B) := by
    have hcore : (α_ H H H).hom ≫ H ◁ (𝒮[H] ▷ H ≫ μ[H]) ≫ μ[H] =
        (H ◁ 𝒮[H] ≫ μ[H]) ▷ H ≫ μ[H] := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← associator_naturality_middle_assoc,
        ← MonObj.mul_assoc, comp_whiskerRight_assoc]
    calc
      H ◁ ((α_ H H B).inv ≫ (𝒮[H] ▷ H ≫ μ[H]) ▷ B) ≫ (α_ H H B).inv ≫ μ[H] ▷ B
      _ = (α_ H H (H ⊗ B)).inv ≫ (α_ (H ⊗ H) H B).inv ≫
          ((α_ H H H).hom ≫ H ◁ (𝒮[H] ▷ H ≫ μ[H]) ≫ μ[H]) ▷ B := by
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal
      _ = (α_ H H (H ⊗ B)).inv ≫ (α_ (H ⊗ H) H B).inv ≫
          (((H ◁ 𝒮[H] ≫ μ[H]) ▷ H ≫ μ[H]) ▷ B) := by
        rw [hcore]
  have hs3 :
      H ◁ (A ◁ (H ◁ ((α_ H H B).inv ≫ (𝒮[H] ▷ H ≫ μ[H]) ▷ B))) ≫
          (α_ H A (H ⊗ (H ⊗ B))).inv ≫ (H ⊗ A) ◁ ((α_ H H B).inv ≫ μ[H] ▷ B) =
        H ◁ (A ◁ ((α_ H H (H ⊗ B)).inv ≫ (α_ (H ⊗ H) H B).inv ≫
          (((H ◁ 𝒮[H] ≫ μ[H]) ▷ H ≫ μ[H]) ▷ B))) ≫ (α_ H A (H ⊗ B)).inv := by
    rw [← associator_inv_naturality_right, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hs3_core]
  have hs4 :
      Δ[H] ▷ (A ⊗ (H ⊗ (H ⊗ B))) ≫ (α_ H H (A ⊗ (H ⊗ (H ⊗ B)))).hom ≫
          H ◁ (α_ H A (H ⊗ (H ⊗ B))).inv =
        (α_ H A (H ⊗ (H ⊗ B))).inv ≫ (Δ[H] ▷ A) ▷ (H ⊗ (H ⊗ B)) ≫
          (α_ H H A).hom ▷ (H ⊗ (H ⊗ B)) ≫ (α_ H (H ⊗ A) (H ⊗ (H ⊗ B))).hom := by
    rw [← cancel_epi (α_ H A (H ⊗ (H ⊗ B))).hom, Iso.hom_inv_id_assoc]
    exact (comul_associator_prefix H A (H ⊗ (H ⊗ B))).symm
  have hmain :
      Monad.ofMonObjLeftFusionInv H A B ≫
        (Δ[H] ▷ (A ⊗ (H ⊗ B)) ≫ (α_ H H (A ⊗ (H ⊗ B))).hom ≫
          H ◁ (α_ H A (H ⊗ B)).inv ≫ H ◁ ((β_ H A).hom ▷ (H ⊗ B)) ≫
          H ◁ (α_ A H (H ⊗ B)).hom ≫ (α_ H A (H ⊗ (H ⊗ B))).inv ≫
          (H ⊗ A) ◁ ((α_ H H B).inv ≫ μ[H] ▷ B)) = 𝟙 ((H ⊗ A) ⊗ (H ⊗ B)) := by
    rw [Monad.ofMonObjLeftFusionInv_def]
    simp only [Category.assoc] at hs1 hs2 hs3 hs4 ⊢
    rw [reassoc_of% (comul_associator_prefix H A (H ⊗ B))]
    rw [reassoc_of% hs1]
    slice_lhs 9 12 =>
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hs2]
    simp only [Category.assoc]
    rw [hs3]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hs4]
    have hmid := hopf_braid_reduce H A B (H ◁ 𝒮[H] ≫ μ[H]) (HopfObj.antipode_right H)
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at hmid ⊢
    rw [reassoc_of% hmid, Iso.hom_inv_id]
  exact (congrArg (Monad.ofMonObjLeftFusionInv H A B ≫ ·)
    (ofMonObj_leftFusion_eq H A B)).trans hmain

/-- The left fusion operator of `Monad.ofMonObj H` is an isomorphism for any Hopf monoid `H`. -/
instance Monad.instIsIsoLeftFusionOfMonObj (H : C) [HopfObj H] (A B : C) :
    IsIso ((Monad.ofMonObj H).leftFusion A B) :=
  ⟨Monad.ofMonObjLeftFusionInv H A B,
    Monad.ofMonObj_leftFusion_comp_inv H A B,
    Monad.ofMonObj_inv_comp_leftFusion H A B⟩

/-- Explicit antipode inverse formula for `inv ((Monad.ofMonObj H).leftFusion A B)`. -/
lemma Monad.inv_ofMonObj_leftFusion_eq (H : C) [HopfObj H] (A B : C) :
    inv ((Monad.ofMonObj H).leftFusion A B) = Monad.ofMonObjLeftFusionInv H A B :=
  IsIso.inv_eq_of_hom_inv_id (Monad.ofMonObj_leftFusion_comp_inv H A B)

end HopfMonoidRepresentable

section SymmetricHopfRepresentable

open scoped MonObj ComonObj HopfObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

/-- For a cocommutative Hopf monoid `H` in a symmetric monoidal category `C`,
`Monad.ofMonObj H` is a Hopf monad. -/
instance Monad.instIsHopfMonadOfMonObj (H : C) [HopfObj H] [IsCommComonObj H] :
    (Monad.ofMonObj H).IsHopfMonad :=
  CategoryTheory.Monad.IsHopfMonad.of_isIso_leftFusion fun A B ↦
    Monad.instIsIsoLeftFusionOfMonObj H A B

/-- For a cocommutative Hopf monoid `H` in a symmetric monoidal category `C`,
`Monad.ofMonObj H` is a symmetric Hopf monad. -/
instance Monad.instIsSymmetricHopfMonadOfMonObj (H : C) [HopfObj H] [IsCommComonObj H] :
    (Monad.ofMonObj H).IsSymmetricHopfMonad where

end SymmetricHopfRepresentable

section ModEquivalenceAndSymmetricMonoidal

open scoped MonObj

local instance instFaithfulModForget {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] (H : C) [MonObj H] : (Mod.forget (D := C) H).Faithful where
  map_injective {_ _} f g h := Mod.hom_ext f g h

section ModEquiv

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] (H : C) [MonObj H]

/-- Convert an Eilenberg–Moore algebra over `Monad.ofMonObj H` to an `H`-module object on the
same carrier. -/
@[expose, simps!, implicit_reducible]
def Mod.algebraOfMonObjToMod :
    CategoryTheory.Monad.Algebra (Monad.ofMonObj H) ⥤ Mod C H where
  obj X :=
    let _ : ModObj H X.A :=
      { smul := X.a
        one_smul := by
          have h := X.unit
          rw [Monad.ofMonObj_η_app] at h
          change η[H] ▷ X.A ≫ X.a = (λ_ X.A).hom
          rw [← cancel_epi (λ_ X.A).inv, Iso.inv_hom_id]
          exact (Category.assoc _ _ _).symm.trans h
        mul_smul := by
          have h := X.assoc
          rw [Monad.ofMonObj_μ_app] at h
          change μ[H] ▷ X.A ≫ X.a = (α_ H H X.A).hom ≫ H ◁ X.a ≫ X.a
          rw [← cancel_epi (α_ H H X.A).inv, Iso.inv_hom_id_assoc]
          exact (Category.assoc _ _ _).symm.trans h }
    ⟨X.A⟩
  map {X Y} φ := Mod.Hom.mk' φ.f (by
    have hh := φ.h
    change H ◁ φ.f ≫ Y.a = X.a ≫ φ.f at hh
    exact hh.symm)

/-- Canonical equivalence (strict isomorphism) of categories between `Mod C H` and
`Monad.Algebra (Monad.ofMonObj H)`, given on the forward direction by
`Monad.comparison (TauCeti.freeModAdjunction H)`. -/
@[expose, simps, implicit_reducible]
def Mod.equivAlgebraOfMonObj :
    Mod C H ≌ CategoryTheory.Monad.Algebra (Monad.ofMonObj H) where
  functor := CategoryTheory.Monad.comparison (TauCeti.freeModAdjunction H)
  inverse := Mod.algebraOfMonObjToMod H
  unitIso := NatIso.ofComponents (fun M ↦
    { hom := Mod.Hom.mk' (𝟙 M.X) (by
        have hc := Mod.forget_map_freeModAdjunction_counit H M
        exact (Category.comp_id _).trans <|
          (Category.id_comp _).symm.trans <|
            congrArg₂ (· ≫ ·) (MonoidalCategory.whiskerLeft_id H M.X).symm hc.symm)
      inv := Mod.Hom.mk' (𝟙 M.X) (by
        have hc := Mod.forget_map_freeModAdjunction_counit H M
        exact (Category.comp_id _).trans <|
          hc.trans <|
            (Category.id_comp _).symm.trans <|
              congrArg (· ≫ γ[H, M.X]) (MonoidalCategory.whiskerLeft_id H M.X).symm)
      hom_inv_id := by ext; exact Category.comp_id _
      inv_hom_id := by ext; exact Category.comp_id _ })
    (fun _ ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun X ↦
    CategoryTheory.Monad.Algebra.isoMk (Iso.refl X.A) (by
      have hc := Mod.forget_map_freeModAdjunction_counit H ((Mod.algebraOfMonObjToMod H).obj X)
      exact (congrArg (· ≫ X.a) (MonoidalCategory.whiskerLeft_id H X.A)).trans <|
        (Category.id_comp X.a).trans <|
          (Category.comp_id X.a).symm.trans <|
            congrArg (· ≫ 𝟙 X.A) hc.symm))
    (fun _ ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp _ := by ext; exact Category.comp_id _

/-- Strict compatibility of `(Mod.equivAlgebraOfMonObj H).functor` with the forgetful functors. -/
lemma Mod.equivAlgebraOfMonObj_functor_comp_forget :
    (Mod.equivAlgebraOfMonObj H).functor ⋙ CategoryTheory.Monad.forget (Monad.ofMonObj H) =
      Mod.forget (D := C) H := rfl

/-- Strict compatibility of `(Mod.equivAlgebraOfMonObj H).inverse` with the forgetful functors. -/
lemma Mod.equivAlgebraOfMonObj_inverse_comp_forget :
    (Mod.equivAlgebraOfMonObj H).inverse ⋙ Mod.forget (D := C) H =
      CategoryTheory.Monad.forget (Monad.ofMonObj H) := rfl

/-- `Monad.comparison (TauCeti.freeModAdjunction H)` is an equivalence of categories (making
`Mod.forget H` monadic). -/
theorem Monad.isEquivalence_comparison_freeModAdjunction :
    (CategoryTheory.Monad.comparison (TauCeti.freeModAdjunction H)).IsEquivalence :=
  (Mod.equivAlgebraOfMonObj H).isEquivalence_functor

end ModEquiv

section ModBraidedMonoidal

open scoped ComonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- Convert an `H`-module object to the corresponding `Monad.ofMonObj H`-algebra. -/
@[expose, simps]
def Mod.toAlgebraOfMonObj (H : C) [MonObj H] (M : Mod C H) :
    CategoryTheory.Monad.Algebra (Monad.ofMonObj H) where
  A := M.X
  a := γ[H, M.X]
  unit := (congrArg (· ≫ γ[H, M.X]) (Monad.ofMonObj_η_app H M.X)).trans <| by
    have h : ((λ_ M.X).inv ≫ η[H] ▷ M.X) ≫ γ[H, M.X] = 𝟙 M.X := by
      rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
    exact h
  assoc := (congrArg (· ≫ γ[H, M.X]) (Monad.ofMonObj_μ_app H M.X)).trans <| by
    have h : ((α_ H H M.X).inv ≫ μ[H] ▷ M.X) ≫ γ[H, M.X] = H ◁ γ[H, M.X] ≫ γ[H, M.X] := by
      rw [Category.assoc, ModObj.mul_smul_self, Iso.inv_hom_id_assoc]
    exact h

/-- Diagonal `H`-module action on `M.X ⊗ N.X` induced by a bimonoid `H`. -/
@[expose, instance_reducible]
noncomputable def Mod.bimonTensorModObj (H : C) [BimonObj H] (M N : Mod C H) :
    ModObj H (M.X ⊗ N.X) where
  smul := OplaxMonoidal.δ (Monad.ofMonObj H : C ⥤ C) M.X N.X ≫ (γ[H, M.X] ⊗ₘ γ[H, N.X])
  one_smul := by
    have h := (Mod.toAlgebraOfMonObj H M ⊗ Mod.toAlgebraOfMonObj H N).unit
    have hη := congrArg (· ≫ (Mod.toAlgebraOfMonObj H M ⊗ Mod.toAlgebraOfMonObj H N).a)
      (Monad.ofMonObj_η_app H (M.X ⊗ N.X))
    have hu : ((λ_ (M.X ⊗ N.X)).inv ≫ η[H] ▷ (M.X ⊗ N.X)) ≫
        (OplaxMonoidal.δ (Monad.ofMonObj H : C ⥤ C) M.X N.X ≫ (γ[H, M.X] ⊗ₘ γ[H, N.X])) =
        𝟙 (M.X ⊗ N.X) := hη.symm.trans h
    change η[H] ▷ (M.X ⊗ N.X) ≫
        (OplaxMonoidal.δ (Monad.ofMonObj H : C ⥤ C) M.X N.X ≫ (γ[H, M.X] ⊗ₘ γ[H, N.X])) =
      (λ_ (M.X ⊗ N.X)).hom
    rw [← cancel_epi (λ_ (M.X ⊗ N.X)).inv, Iso.inv_hom_id]
    exact (Category.assoc _ _ _).symm.trans hu
  mul_smul := by
    have h := (Mod.toAlgebraOfMonObj H M ⊗ Mod.toAlgebraOfMonObj H N).assoc
    have hμ := congrArg (· ≫ (Mod.toAlgebraOfMonObj H M ⊗ Mod.toAlgebraOfMonObj H N).a)
      (Monad.ofMonObj_μ_app H (M.X ⊗ N.X))
    have ha : ((α_ H H (M.X ⊗ N.X)).inv ≫ μ[H] ▷ (M.X ⊗ N.X)) ≫
        (OplaxMonoidal.δ (Monad.ofMonObj H : C ⥤ C) M.X N.X ≫ (γ[H, M.X] ⊗ₘ γ[H, N.X])) =
        H ◁ (OplaxMonoidal.δ (Monad.ofMonObj H : C ⥤ C) M.X N.X ≫ (γ[H, M.X] ⊗ₘ γ[H, N.X])) ≫
          (OplaxMonoidal.δ (Monad.ofMonObj H : C ⥤ C) M.X N.X ≫ (γ[H, M.X] ⊗ₘ γ[H, N.X])) :=
      hμ.symm.trans h
    change μ[H] ▷ (M.X ⊗ N.X) ≫
        (OplaxMonoidal.δ (Monad.ofMonObj H : C ⥤ C) M.X N.X ≫ (γ[H, M.X] ⊗ₘ γ[H, N.X])) =
      (α_ H H (M.X ⊗ N.X)).hom ≫
        H ◁ (OplaxMonoidal.δ (Monad.ofMonObj H : C ⥤ C) M.X N.X ≫ (γ[H, M.X] ⊗ₘ γ[H, N.X])) ≫
          (OplaxMonoidal.δ (Monad.ofMonObj H : C ⥤ C) M.X N.X ≫ (γ[H, M.X] ⊗ₘ γ[H, N.X]))
    rw [← cancel_epi (α_ H H (M.X ⊗ N.X)).inv, Iso.inv_hom_id_assoc]
    exact (Category.assoc _ _ _).symm.trans ha

/-- Trivial `H`-module action on `𝟙_ C` induced by the counit of a bimonoid `H`. -/
@[expose, instance_reducible]
noncomputable def Mod.bimonUnitModObj (H : C) [BimonObj H] : ModObj H (𝟙_ C) where
  smul := OplaxMonoidal.η (Monad.ofMonObj H : C ⥤ C)
  one_smul := by
    have h := CategoryTheory.Monad.η_app_unit_comp_η (Monad.ofMonObj H)
    have hη := congrArg (· ≫ OplaxMonoidal.η (Monad.ofMonObj H : C ⥤ C))
      (Monad.ofMonObj_η_app H (𝟙_ C))
    have hu : ((λ_ (𝟙_ C)).inv ≫ η[H] ▷ 𝟙_ C) ≫ OplaxMonoidal.η (Monad.ofMonObj H : C ⥤ C) =
        𝟙 (𝟙_ C) := hη.symm.trans h
    change η[H] ▷ 𝟙_ C ≫ OplaxMonoidal.η (Monad.ofMonObj H : C ⥤ C) = (λ_ (𝟙_ C)).hom
    rw [← cancel_epi (λ_ (𝟙_ C)).inv, Iso.inv_hom_id]
    exact (Category.assoc _ _ _).symm.trans hu
  mul_smul := by
    have h := CategoryTheory.Monad.μ_app_unit_comp_η (Monad.ofMonObj H)
    have hμ := congrArg (· ≫ OplaxMonoidal.η (Monad.ofMonObj H : C ⥤ C))
      (Monad.ofMonObj_μ_app H (𝟙_ C))
    have ha : ((α_ H H (𝟙_ C)).inv ≫ μ[H] ▷ 𝟙_ C) ≫ OplaxMonoidal.η (Monad.ofMonObj H : C ⥤ C) =
        H ◁ OplaxMonoidal.η (Monad.ofMonObj H : C ⥤ C) ≫
          OplaxMonoidal.η (Monad.ofMonObj H : C ⥤ C) :=
      hμ.symm.trans h
    change μ[H] ▷ 𝟙_ C ≫ OplaxMonoidal.η (Monad.ofMonObj H : C ⥤ C) =
      (α_ H H (𝟙_ C)).hom ≫ H ◁ OplaxMonoidal.η (Monad.ofMonObj H : C ⥤ C) ≫
        OplaxMonoidal.η (Monad.ofMonObj H : C ⥤ C)
    rw [← cancel_epi (α_ H H (𝟙_ C)).inv, Iso.inv_hom_id_assoc]
    exact (Category.assoc _ _ _).symm.trans ha

/-- Tensor product of `H`-modules induced by a bimonoid `H`, with carrier strictly `M.X ⊗ N.X`. -/
noncomputable abbrev Mod.bimonTensorObj (H : C) [BimonObj H] (M N : Mod C H) : Mod C H :=
  @CategoryTheory.Mod.mk C _ _ C _ _ H _ (M.X ⊗ N.X) (Mod.bimonTensorModObj H M N)

/-- Tensor unit in `Mod C H` induced by a bimonoid `H`, with carrier strictly `𝟙_ C`. -/
noncomputable abbrev Mod.bimonTensorUnit (H : C) [BimonObj H] : Mod C H :=
  @CategoryTheory.Mod.mk C _ _ C _ _ H _ (𝟙_ C) (Mod.bimonUnitModObj H)

/-- Monoidal structure data on `Mod C H` induced by the bimonad `Monad.ofMonObj H`. Defined as an
`@[instance_reducible] def` (not a global instance) to avoid conflicts with the balanced tensor
product of modules over commutative monoids. -/
@[expose, instance_reducible]
noncomputable def Mod.bimonMonoidalCategoryStruct (H : C) [BimonObj H] :
    MonoidalCategoryStruct (Mod C H) where
  tensorObj M N := Mod.bimonTensorObj H M N
  whiskerLeft M _ _ g := Mod.Hom.mk' (M.X ◁ g.hom) (by
    change ((Δ[H] ▷ (M.X ⊗ _) ≫ tensorμ H H M.X _) ≫ (γ[H, M.X] ⊗ₘ γ[H, _])) ≫ M.X ◁ g.hom =
      H ◁ (M.X ◁ g.hom) ≫
        (Δ[H] ▷ (M.X ⊗ _) ≫ tensorμ H H M.X _) ≫ (γ[H, M.X] ⊗ₘ γ[H, _])
    have hnat : H ◁ (M.X ◁ g.hom) ≫ (Δ[H] ▷ (M.X ⊗ _) ≫ tensorμ H H M.X _) =
        (Δ[H] ▷ (M.X ⊗ _) ≫ tensorμ H H M.X _) ≫ (H ⊗ M.X) ◁ (H ◁ g.hom) :=
      (OplaxMonoidal.δ_natural_right (Monad.ofMonObj H : C ⥤ C) M.X g.hom).symm
    have hg : γ[H, _] ≫ g.hom = H ◁ g.hom ≫ γ[H, _] := g.isModHom.smul_hom
    simp only [Category.assoc]
    rw [reassoc_of% hnat, tensorHom_comp_whiskerLeft, whiskerLeft_comp_tensorHom, hg])
  whiskerRight f N := Mod.Hom.mk' (f.hom ▷ N.X) (by
    change ((Δ[H] ▷ (_ ⊗ N.X) ≫ tensorμ H H _ N.X) ≫ (γ[H, _] ⊗ₘ γ[H, N.X])) ≫ f.hom ▷ N.X =
      H ◁ (f.hom ▷ N.X) ≫
        (Δ[H] ▷ (_ ⊗ N.X) ≫ tensorμ H H _ N.X) ≫ (γ[H, _] ⊗ₘ γ[H, N.X])
    have hnat : H ◁ (f.hom ▷ N.X) ≫ (Δ[H] ▷ (_ ⊗ N.X) ≫ tensorμ H H _ N.X) =
        (Δ[H] ▷ (_ ⊗ N.X) ≫ tensorμ H H _ N.X) ≫ (H ◁ f.hom) ▷ (H ⊗ N.X) :=
      (OplaxMonoidal.δ_natural_left (Monad.ofMonObj H : C ⥤ C) f.hom N.X).symm
    have hf : γ[H, _] ≫ f.hom = H ◁ f.hom ≫ γ[H, _] := f.isModHom.smul_hom
    simp only [Category.assoc]
    rw [reassoc_of% hnat, tensorHom_comp_whiskerRight, whiskerRight_comp_tensorHom, hf])
  tensorHom f g := Mod.Hom.mk' (f.hom ⊗ₘ g.hom) (by
    change ((Δ[H] ▷ (_ ⊗ _) ≫ tensorμ H H _ _) ≫ (γ[H, _] ⊗ₘ γ[H, _])) ≫ (f.hom ⊗ₘ g.hom) =
      H ◁ (f.hom ⊗ₘ g.hom) ≫
        (Δ[H] ▷ (_ ⊗ _) ≫ tensorμ H H _ _) ≫ (γ[H, _] ⊗ₘ γ[H, _])
    have hnat : H ◁ (f.hom ⊗ₘ g.hom) ≫ (Δ[H] ▷ (_ ⊗ _) ≫ tensorμ H H _ _) =
        (Δ[H] ▷ (_ ⊗ _) ≫ tensorμ H H _ _) ≫ (H ◁ f.hom ⊗ₘ H ◁ g.hom) :=
      (OplaxMonoidal.δ_natural (Monad.ofMonObj H : C ⥤ C) f.hom g.hom).symm
    have hf : γ[H, _] ≫ f.hom = H ◁ f.hom ≫ γ[H, _] := f.isModHom.smul_hom
    have hg : γ[H, _] ≫ g.hom = H ◁ g.hom ≫ γ[H, _] := g.isModHom.smul_hom
    simp only [Category.assoc]
    rw [reassoc_of% hnat, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hf, hg])
  tensorUnit := Mod.bimonTensorUnit H
  associator M N P :=
    let e := (CategoryTheory.Monad.Algebra.instMonoidalCategoryStruct
      (Monad.ofMonObj H)).associator
      (Mod.toAlgebraOfMonObj H M) (Mod.toAlgebraOfMonObj H N) (Mod.toAlgebraOfMonObj H P)
    { hom := Mod.Hom.mk' (α_ M.X N.X P.X).hom e.hom.h.symm
      inv := Mod.Hom.mk' (α_ M.X N.X P.X).inv e.inv.h.symm
      hom_inv_id := by ext; exact (α_ M.X N.X P.X).hom_inv_id
      inv_hom_id := by ext; exact (α_ M.X N.X P.X).inv_hom_id }
  leftUnitor M :=
    let e := (CategoryTheory.Monad.Algebra.instMonoidalCategoryStruct
      (Monad.ofMonObj H)).leftUnitor
      (Mod.toAlgebraOfMonObj H M)
    { hom := Mod.Hom.mk' (λ_ M.X).hom e.hom.h.symm
      inv := Mod.Hom.mk' (λ_ M.X).inv e.inv.h.symm
      hom_inv_id := by ext; exact (λ_ M.X).hom_inv_id
      inv_hom_id := by ext; exact (λ_ M.X).inv_hom_id }
  rightUnitor M :=
    let e := (CategoryTheory.Monad.Algebra.instMonoidalCategoryStruct
      (Monad.ofMonObj H)).rightUnitor
      (Mod.toAlgebraOfMonObj H M)
    { hom := Mod.Hom.mk' (ρ_ M.X).hom e.hom.h.symm
      inv := Mod.Hom.mk' (ρ_ M.X).inv e.inv.h.symm
      hom_inv_id := by ext; exact (ρ_ M.X).hom_inv_id
      inv_hom_id := by ext; exact (ρ_ M.X).inv_hom_id }

/-- Monoidal category structure on `Mod C H` transferred from `Monad.Algebra (Monad.ofMonObj H)`
via `Mod.forget H` for a bimonoid `H`. -/
@[expose, instance_reducible]
noncomputable def Mod.bimonMonoidalCategory (H : C) [BimonObj H] : MonoidalCategory (Mod C H) :=
  let _ := Mod.bimonMonoidalCategoryStruct H
  Monoidal.induced (Mod.forget (D := C) H)
    { μIso := fun _ _ ↦ Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := fun M _ _ g ↦ by
        change M.X ◁ g.hom = 𝟙 (M.X ⊗ _) ≫ (M.X ◁ g.hom) ≫ 𝟙 (M.X ⊗ _)
        rw [Category.id_comp, Category.comp_id]
      whiskerRight_eq := fun f N ↦ by
        change f.hom ▷ N.X = 𝟙 (_ ⊗ N.X) ≫ (f.hom ▷ N.X) ≫ 𝟙 (_ ⊗ N.X)
        rw [Category.id_comp, Category.comp_id]
      tensorHom_eq := fun f g ↦ by
        change f.hom ⊗ₘ g.hom = 𝟙 (_ ⊗ _) ≫ (f.hom ⊗ₘ g.hom) ≫ 𝟙 (_ ⊗ _)
        rw [Category.id_comp, Category.comp_id]
      associator_eq := fun _ _ _ ↦ by
        change (α_ _ _ _).hom = ((𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (α_ _ _ _).hom ≫ ((𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _))
        rw [id_tensorHom_id, id_tensorHom_id, Category.id_comp, Category.id_comp,
          Category.comp_id, Category.comp_id]
      leftUnitor_eq := fun _ ↦ by
        change (λ_ _).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (λ_ _).hom
        rw [id_tensorHom_id, Category.id_comp, Category.id_comp]
      rightUnitor_eq := fun _ ↦ by
        change (ρ_ _).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (ρ_ _).hom
        rw [id_tensorHom_id, Category.id_comp, Category.id_comp] }

/-- `Mod.forget H : Mod C H ⥤ C` is strict strong monoidal with respect to
`Mod.bimonMonoidalCategory H`. -/
@[expose, instance_reducible]
noncomputable def Mod.bimonMonoidalForget (H : C) [BimonObj H] :
    let _ := Mod.bimonMonoidalCategory H
    (Mod.forget (D := C) H).Monoidal :=
  let _ := Mod.bimonMonoidalCategory H
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun f N ↦ by
        change (f.hom ▷ N.X) ≫ 𝟙 (_ ⊗ N.X) = 𝟙 (_ ⊗ N.X) ≫ (f.hom ▷ N.X)
        rw [Category.comp_id, Category.id_comp]
      μIso_hom_natural_right := fun M g ↦ by
        change (M.X ◁ g.hom) ≫ 𝟙 (M.X ⊗ _) = 𝟙 (M.X ⊗ _) ≫ (M.X ◁ g.hom)
        rw [Category.comp_id, Category.id_comp]
      associativity := fun _ _ _ ↦ by
        change (𝟙 _ ▷ _) ≫ 𝟙 _ ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ (_ ◁ 𝟙 _) ≫ 𝟙 _
        rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
          Category.id_comp, Category.comp_id, Category.comp_id]
      left_unitality := fun _ ↦ by
        change (λ_ _).hom = (𝟙 _ ▷ _) ≫ 𝟙 _ ≫ (λ_ _).hom
        rw [id_whiskerRight, Category.id_comp, Category.id_comp]
      right_unitality := fun _ ↦ by
        change (ρ_ _).hom = (_ ◁ 𝟙 _) ≫ 𝟙 _ ≫ (ρ_ _).hom
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp] }

end ModBraidedMonoidal

section ModSymmetricMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Braided monoidal category structure on `Mod C H` for a cocommutative bimonoid `H` in a
symmetric monoidal category `C`. -/
@[expose, instance_reducible]
noncomputable def Mod.bimonBraidedCategory (H : C) [BimonObj H] [IsCommComonObj H] :
    let _ := Mod.bimonMonoidalCategory H
    BraidedCategory (Mod C H) :=
  let _ := Mod.bimonMonoidalCategory H
  let _ := Mod.bimonMonoidalForget H
  BraidedCategory.ofFaithful (Mod.forget (D := C) H)
    (fun M N ↦
      { hom := Mod.Hom.mk' (M := M ⊗ N) (N := N ⊗ M) (β_ M.X N.X).hom (by
          have hbr := ((CategoryTheory.Monad.Algebra.instBraidedCategory
            (Monad.ofMonObj H)).braiding
            (Mod.toAlgebraOfMonObj H M) (Mod.toAlgebraOfMonObj H N)).hom.h
          exact hbr.symm)
        inv := Mod.Hom.mk' (M := N ⊗ M) (N := M ⊗ N) (β_ M.X N.X).inv (by
          have hbr := ((CategoryTheory.Monad.Algebra.instBraidedCategory
            (Monad.ofMonObj H)).braiding
            (Mod.toAlgebraOfMonObj H M) (Mod.toAlgebraOfMonObj H N)).inv.h
          exact hbr.symm)
        hom_inv_id := by ext; exact (β_ M.X N.X).hom_inv_id
        inv_hom_id := by ext; exact (β_ M.X N.X).inv_hom_id })
    (fun M N ↦ by
      change 𝟙 (M.X ⊗ N.X) ≫ (β_ M.X N.X).hom = (β_ M.X N.X).hom ≫ 𝟙 (N.X ⊗ M.X)
      rw [Category.id_comp, Category.comp_id])

/-- `Mod.forget H` is a braided monoidal functor with respect to `Mod.bimonBraidedCategory H`. -/
@[expose, instance_reducible]
noncomputable def Mod.bimonBraidedForget (H : C) [BimonObj H] [IsCommComonObj H] :
    let _ := Mod.bimonMonoidalCategory H
    let _ := Mod.bimonBraidedCategory H
    (Mod.forget (D := C) H).Braided :=
  let _ := Mod.bimonMonoidalCategory H
  let _ := Mod.bimonBraidedCategory H
  { toMonoidal := Mod.bimonMonoidalForget H
    braided := fun M N ↦ by
      change 𝟙 (M.X ⊗ N.X) ≫ (β_ M.X N.X).hom = (β_ M.X N.X).hom ≫ 𝟙 (N.X ⊗ M.X)
      rw [Category.id_comp, Category.comp_id] }

/-- Symmetric monoidal category structure on `Mod C H` for a cocommutative bimonoid `H` in a
symmetric monoidal category `C` (corresponding to `MOD(H) = X^{H ⊗ -}`). -/
@[expose, instance_reducible]
noncomputable def Mod.bimonSymmetricCategory (H : C) [BimonObj H] [IsCommComonObj H] :
    let _ := Mod.bimonMonoidalCategory H
    let _ := Mod.bimonBraidedCategory H
    SymmetricCategory (Mod C H) :=
  let _ := Mod.bimonMonoidalCategory H
  let _ := Mod.bimonBraidedCategory H
  let _ := Mod.bimonBraidedForget H
  SymmetricCategory.ofFaithful (Mod.forget (D := C) H)

/-- The canonical comparison equivalence functor `(Mod.equivAlgebraOfMonObj H).functor`
is braided strong monoidal between `Mod C H` and `Monad.Algebra (Monad.ofMonObj H)`. -/
@[expose, instance_reducible]
noncomputable def Mod.bimonBraidedComparison (H : C) [BimonObj H] [IsCommComonObj H] :
    let _ := Mod.bimonMonoidalCategory H
    let _ := Mod.bimonBraidedCategory H
    (Mod.equivAlgebraOfMonObj H).functor.Braided :=
  let _ := Mod.bimonMonoidalCategory H
  let _ := Mod.bimonBraidedCategory H
  let hCore : (Mod.equivAlgebraOfMonObj H).functor.CoreMonoidal :=
    { εIso := CategoryTheory.Monad.Algebra.isoMk
        (A := 𝟙_ (CategoryTheory.Monad.Algebra (Monad.ofMonObj H)))
        (B := (Mod.equivAlgebraOfMonObj H).functor.obj (𝟙_ (Mod C H)))
        (Iso.refl (𝟙_ C)) (by
          have hc := Mod.forget_map_freeModAdjunction_counit H (𝟙_ (Mod C H))
          exact (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id H (𝟙_ C))).trans <|
            (Category.id_comp _).trans <|
              hc.trans (Category.comp_id _).symm)
      μIso := fun M N ↦ CategoryTheory.Monad.Algebra.isoMk
        (A := (Mod.equivAlgebraOfMonObj H).functor.obj M ⊗
          (Mod.equivAlgebraOfMonObj H).functor.obj N)
        (B := (Mod.equivAlgebraOfMonObj H).functor.obj (M ⊗ N))
        (Iso.refl (M.X ⊗ N.X)) (by
          have hcMN := Mod.forget_map_freeModAdjunction_counit H (M ⊗ N)
          have hcM := Mod.forget_map_freeModAdjunction_counit H M
          have hcN := Mod.forget_map_freeModAdjunction_counit H N
          have hR : (OplaxMonoidal.δ (Monad.ofMonObj H : C ⥤ C) M.X N.X ≫
              ((Mod.forget (D := C) H).map ((TauCeti.freeModAdjunction H).counit.app M) ⊗ₘ
                (Mod.forget (D := C) H).map ((TauCeti.freeModAdjunction H).counit.app N))) ≫
              𝟙 (M.X ⊗ N.X) =
            OplaxMonoidal.δ (Monad.ofMonObj H : C ⥤ C) M.X N.X ≫ (γ[H, M.X] ⊗ₘ γ[H, N.X]) := by
            exact (Category.comp_id _).trans <|
              congrArg (OplaxMonoidal.δ (Monad.ofMonObj H : C ⥤ C) M.X N.X ≫ ·)
                (congrArg₂ (· ⊗ₘ ·) hcM hcN)
          exact (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id H (M.X ⊗ N.X))).trans <|
            (Category.id_comp _).trans <| hcMN.trans hR.symm)
      μIso_hom_natural_left := fun f N ↦ by
        ext
        change (f.hom ▷ N.X) ≫ 𝟙 (_ ⊗ N.X) = 𝟙 (_ ⊗ N.X) ≫ (f.hom ▷ N.X)
        rw [Category.comp_id, Category.id_comp]
      μIso_hom_natural_right := fun M g ↦ by
        ext
        change (M.X ◁ g.hom) ≫ 𝟙 (M.X ⊗ _) = 𝟙 (M.X ⊗ _) ≫ (M.X ◁ g.hom)
        rw [Category.comp_id, Category.id_comp]
      associativity := fun _ _ _ ↦ by
        ext
        change (𝟙 _ ▷ _) ≫ 𝟙 _ ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ (_ ◁ 𝟙 _) ≫ 𝟙 _
        rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
          Category.id_comp, Category.comp_id, Category.comp_id]
      left_unitality := fun _ ↦ by
        ext
        change (λ_ _).hom = (𝟙 _ ▷ _) ≫ 𝟙 _ ≫ (λ_ _).hom
        rw [id_whiskerRight, Category.id_comp, Category.id_comp]
      right_unitality := fun _ ↦ by
        ext
        change (ρ_ _).hom = (_ ◁ 𝟙 _) ≫ 𝟙 _ ≫ (ρ_ _).hom
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp] }
  let _ := hCore.toMonoidal
  { braided := fun M N ↦ by
      ext
      change 𝟙 (M.X ⊗ N.X) ≫ (β_ M.X N.X).hom = (β_ M.X N.X).hom ≫ 𝟙 (N.X ⊗ M.X)
      rw [Category.id_comp, Category.comp_id] }

end ModSymmetricMonoidal

end ModEquivalenceAndSymmetricMonoidal

end RepresentableHopfMonad

end PaperLib.CategoryTheory
