/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import PaperLib.CategoryTheory.Enriched.MonoidalBaseChange
public import PaperLib.CategoryTheory.Monad.Strong

/-!
# Commutative Strong Monad Base Change and Enriched Self-Monoidal Categories

Building on `PaperLib.CategoryTheory.Enriched.MonoidalBaseChange` and
`PaperLib.CategoryTheory.Monad.Strong`, this module formalizes the following results under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Commutative Strong Monad Change of Base**:
   Canonical `LaxMonoidal` and `LaxBraided` structures on `T.toFunctor` for a commutative strong
   monad `T : Monad V` via Kock's double strength `dstLeft`
   (`CategoryTheory.Monad.RightStrength.laxMonoidal`,
   `CategoryTheory.Monad.RightStrength.laxBraided`), inherited enriched `(symmetric) monoidal`
   structure on `TransportEnrichment T.toFunctor C`, and the unit `V`-functor
   `CategoryTheory.Monad.unitEnrichedFunctor` whose underlying functor coincides with the strict
   `(symmetric) monoidal` change-of-base functor `EnrichedCat.forgetChangeOfBase T.toFunctor C`.
2. **Self-Enrichment and Nontrivial Witnesses**:
   Symmetric monoidal self-enrichment
   `CategoryTheory.EnrichedSymmetricMonoidalCategory.selfEnrichment` for any symmetric monoidal
   closed category `V` and a concrete `[Nontrivial]` witness on `Type 0` along the commutative
   writer monad `writerTypeMonad ℕ`.

## Main definitions

- `CategoryTheory.Monad.RightStrength.laxMonoidal`,
  `CategoryTheory.Monad.RightStrength.laxBraided`: canonical symmetric lax monoidal structure on
  a commutative strong monad.
- `CategoryTheory.Monad.transportEnrichedMonoidalCategory`,
  `CategoryTheory.Monad.transportEnrichedSymmetricMonoidalCategory`: transported enriched
  `(symmetric) monoidal` category structures along a commutative strong monad.
- `CategoryTheory.Monad.unitEnrichedFunctor`: `V`-enriched functor induced by the monad unit.
- `CategoryTheory.MonoidalClosed.selfTensorEnrichedFunctor`,
  `CategoryTheory.MonoidalClosed.enrichedSymmetricMonoidalCategorySelf`,
  `CategoryTheory.EnrichedSymmetricMonoidalCategory.selfEnrichment`: symmetric monoidal
  self-enrichment of a symmetric monoidal closed category.

## Main results

- `CategoryTheory.Monad.unitEnrichedFunctor_forget`: forgetting enrichment of `unitEnrichedFunctor`
  recovers `EnrichedCat.forgetChangeOfBase T.toFunctor C`.
- `CategoryTheory.EnrichedSymmetricMonoidalCategory.typeZero_writerNat_nontrivial`: concrete
  `[Nontrivial]` witness on `Type 0` transported along `writerTypeMonad ℕ`.

## References

- G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Cambridge Univ. Press, 1982, Ch. 1.
- A. Kock, "Monads on symmetric monoidal closed categories", *Arch. Math.* 21 (1970), 1–10,
  doi:10.1007/bf01220868.
- A. Kock, "Strong functors and monoidal monads", *Arch. Math.* 23 (1972), 113–120,
  doi:10.1007/bf01304852.
- F. Borceux, *Handbook of Categorical Algebra: Volume 2*, Cambridge Univ. Press, 1994,
  doi:10.1017/cbo9780511525865.
- G. S. H. Cruttwell, *Normed Spaces and the Change of Base for Enriched Categories*, Ph.D. thesis,
  Dalhousie Univ., 2008, Ch. 4–5.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory SymmetricCategory

namespace CategoryTheory

section CommutativeMonadBaseChange

universe w v u

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]

namespace Monad.RightStrength

/-- Every commutative strong monad `T : Monad V` induces a canonical `LaxMonoidal` structure on
`T.toFunctor` with `ε = T.η.app (𝟙_ V)` and `μ A B = τ.dstLeft A B`. -/
@[expose, instance_reducible]
def laxMonoidal {T : Monad V} {τ : T.RightStrength} (hτ : τ.IsCommutative) :
    T.toFunctor.LaxMonoidal where
  ε := T.η.app (𝟙_ V)
  μ A B := τ.dstLeft A B
  μ_natural_left f X' := τ.dstLeft_naturality_left f X'
  μ_natural_right X' f := τ.dstLeft_naturality_right X' f
  associativity A B D := τ.dstLeft_associativity hτ A B D
  left_unitality B := (τ.dstLeft_leftUnitality B).symm
  right_unitality A := (τ.dstLeft_rightUnitality A).symm

/-- Every commutative strong monad `T : Monad V` induces a canonical `LaxBraided` (symmetric lax
monoidal) structure on `T.toFunctor`. -/
@[expose, instance_reducible]
def laxBraided {T : Monad V} {τ : T.RightStrength} (hτ : τ.IsCommutative) :
    T.toFunctor.LaxBraided where
  toLaxMonoidal := τ.laxMonoidal hτ
  braided A B := τ.dstLeft_braiding hτ A B

end Monad.RightStrength

namespace Monad

/-- For a commutative strong monad `(T, τ)` on `V` and an enriched monoidal `V`-category `C`,
`TransportEnrichment T.toFunctor C` inherits an enriched monoidal `V`-category structure. -/
@[expose, instance_reducible]
noncomputable def transportEnrichedMonoidalCategory {T : Monad V} {τ : T.RightStrength}
    (hτ : τ.IsCommutative) (C : Type u) [EnrichedCategory V C] [EnrichedMonoidalCategory V C] :
    let : T.toFunctor.LaxBraided := τ.laxBraided hτ
    EnrichedMonoidalCategory V (TransportEnrichment T.toFunctor C) :=
  let : T.toFunctor.LaxBraided := τ.laxBraided hτ
  TransportEnrichment.enrichedMonoidalCategory T.toFunctor C

/-- For a commutative strong monad `(T, τ)` on `V` and a symmetric enriched monoidal `V`-category
`C`, `TransportEnrichment T.toFunctor C` inherits a symmetric enriched monoidal `V`-category
structure. -/
@[expose, instance_reducible]
noncomputable def transportEnrichedSymmetricMonoidalCategory {T : Monad V} {τ : T.RightStrength}
    (hτ : τ.IsCommutative) (C : Type u) [EnrichedCategory V C]
    [EnrichedSymmetricMonoidalCategory V C] :
    let : T.toFunctor.LaxBraided := τ.laxBraided hτ
    EnrichedSymmetricMonoidalCategory V (TransportEnrichment T.toFunctor C) :=
  let : T.toFunctor.LaxBraided := τ.laxBraided hτ
  TransportEnrichment.enrichedSymmetricMonoidalCategory T.toFunctor C

/-- The unit `T.η` of a commutative strong monad `(T, τ)` induces a `V`-enriched functor
`C ⥤ TransportEnrichment T.toFunctor C` acting as the identity on objects and `T.η.app (X ⟶[V] Y)`
on hom-objects. -/
@[expose]
def unitEnrichedFunctor {T : Monad V} (τ : T.RightStrength) (hτ : τ.IsCommutative)
    (C : Type u) [EnrichedCategory V C] :
    let : T.toFunctor.LaxMonoidal := τ.laxMonoidal hτ
    EnrichedFunctor V C (TransportEnrichment T.toFunctor C) :=
  let : T.toFunctor.LaxMonoidal := τ.laxMonoidal hτ
  { obj := fun X ↦ transportObjOf T.toFunctor X
    map := fun X Y ↦ T.η.app (X ⟶[V] Y)
    map_id := fun X ↦ T.η.naturality (eId V X)
    map_comp := fun X Y Z ↦ by
      have hu : (T.η.app (X ⟶[V] Y) ⊗ₘ T.η.app (Y ⟶[V] Z)) ≫
          τ.dstLeft (X ⟶[V] Y) (Y ⟶[V] Z) = T.η.app ((X ⟶[V] Y) ⊗ (Y ⟶[V] Z)) :=
        τ.dstLeft_unit (X ⟶[V] Y) (Y ⟶[V] Z)
      change eComp V X Y Z ≫ T.η.app (X ⟶[V] Z) =
        (T.η.app (X ⟶[V] Y) ⊗ₘ T.η.app (Y ⟶[V] Z)) ≫ τ.dstLeft (X ⟶[V] Y) (Y ⟶[V] Z) ≫
          T.map (eComp V X Y Z)
      exact ((T.η.naturality (eComp V X Y Z)).trans
        (congrArg (· ≫ T.map (eComp V X Y Z)) hu.symm)).trans (Category.assoc _ _ _) }

/-- Object action of `unitEnrichedFunctor`. -/
lemma unitEnrichedFunctor_obj {T : Monad V} (τ : T.RightStrength) (hτ : τ.IsCommutative)
    (C : Type u) [EnrichedCategory V C] (X : C) :
    let : T.toFunctor.LaxMonoidal := τ.laxMonoidal hτ
    (unitEnrichedFunctor τ hτ C).obj X = transportObjOf T.toFunctor X :=
  rfl

/-- Hom-object action of `unitEnrichedFunctor`. -/
lemma unitEnrichedFunctor_map {T : Monad V} (τ : T.RightStrength) (hτ : τ.IsCommutative)
    (C : Type u) [EnrichedCategory V C] (X Y : C) :
    let : T.toFunctor.LaxMonoidal := τ.laxMonoidal hτ
    (unitEnrichedFunctor τ hτ C).map X Y = T.η.app (X ⟶[V] Y) :=
  rfl

/-- Forgetting enrichment of `unitEnrichedFunctor τ hτ C` coincides with
`EnrichedCat.forgetChangeOfBase T.toFunctor C` (and is therefore strict monoidal and braided). -/
theorem unitEnrichedFunctor_forget {T : Monad V} (τ : T.RightStrength) (hτ : τ.IsCommutative)
    (C : Type u) [EnrichedCategory V C] :
    let : T.toFunctor.LaxMonoidal := τ.laxMonoidal hτ
    (unitEnrichedFunctor τ hτ C).forget = EnrichedCat.forgetChangeOfBase T.toFunctor C := by
  let : T.toFunctor.LaxMonoidal := τ.laxMonoidal hτ
  refine Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  change ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f ≫ T.η.app _) =
    𝟙 _ ≫ ForgetEnrichment.homOf V
      (X := transportObjOf T.toFunctor (ForgetEnrichment.to V X))
      (Y := transportObjOf T.toFunctor (ForgetEnrichment.to V Y))
      (T.η.app (𝟙_ V) ≫ T.map (ForgetEnrichment.homTo V f)) ≫ 𝟙 _
  rw [Category.comp_id, Category.id_comp]
  apply congrArg (ForgetEnrichment.homOf V
    (X := transportObjOf T.toFunctor (ForgetEnrichment.to V X))
    (Y := transportObjOf T.toFunctor (ForgetEnrichment.to V Y)))
  exact T.η.naturality (ForgetEnrichment.homTo V f)

end Monad

end CommutativeMonadBaseChange

section SelfEnrichmentAndWitnesses

universe w v

namespace MonoidalClosed

section Self

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V] [MonoidalClosed V]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Self-enriched tensor product `V`-functor `V × V ⥤ V` for a symmetric monoidal closed category
`V`, given on hom-objects by currying `tensorμ ≫ (ev ⊗ₘ ev)`. -/
@[expose, simps]
noncomputable def selfTensorEnrichedFunctor : EnrichedFunctor V (V × V) V where
  obj P := P.1 ⊗ P.2
  map P Q :=
    MonoidalClosed.curry
      (tensorμ P.1 P.2 ((ihom P.1).obj Q.1) ((ihom P.2).obj Q.2) ≫
        ((ihom.ev P.1).app Q.1 ⊗ₘ (ihom.ev P.2).app Q.2))
  map_id P := by
    apply MonoidalClosed.uncurry_injective
    simp only [TauCeti.eId_tensor_eq, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, enrichedCategorySelf_id, MonoidalClosed.id_eq,
      enrichedCategorySelf_hom]
    rw [MonoidalCategory.whiskerLeft_comp_assoc, tensorμ_natural_right_assoc,
      tensorHom_comp_tensorHom, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app, ← tensor_right_unitality]
  map_comp P Q R := by
    -- Step 1: transpose via `MonoidalClosed.uncurry_injective` and expand `tensorμ` naturality
    apply MonoidalClosed.uncurry_injective
    simp only [TauCeti.eComp_tensor_eq, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, enrichedCategorySelf_comp, MonoidalClosed.comp_eq,
      MonoidalClosed.compTranspose_eq, enrichedCategorySelf_hom]
    rw [MonoidalCategory.whiskerLeft_comp_assoc, tensorμ_natural_right_assoc,
      tensorHom_comp_tensorHom, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
    dsimp only [Functor.id_obj]
    -- Step 2: evaluate the right-hand composite into two sequential `tensorμ` + `ev` layers
    have hR :
        (P.1 ⊗ P.2) ◁
            (MonoidalClosed.curry
                (tensorμ P.1 P.2 ((ihom P.1).obj Q.1) ((ihom P.2).obj Q.2) ≫
                  ((ihom.ev P.1).app Q.1 ⊗ₘ (ihom.ev P.2).app Q.2)) ⊗ₘ
              MonoidalClosed.curry
                (tensorμ Q.1 Q.2 ((ihom Q.1).obj R.1) ((ihom Q.2).obj R.2) ≫
                  ((ihom.ev Q.1).app R.1 ⊗ₘ (ihom.ev Q.2).app R.2))) ≫
          (α_ (P.1 ⊗ P.2) ((ihom (P.1 ⊗ P.2)).obj (Q.1 ⊗ Q.2))
            ((ihom (Q.1 ⊗ Q.2)).obj (R.1 ⊗ R.2))).inv ≫
          (ihom.ev (P.1 ⊗ P.2)).app (Q.1 ⊗ Q.2) ▷ ((ihom (Q.1 ⊗ Q.2)).obj (R.1 ⊗ R.2)) ≫
          (ihom.ev (Q.1 ⊗ Q.2)).app (R.1 ⊗ R.2) =
        (α_ (P.1 ⊗ P.2) ((ihom P.1).obj Q.1 ⊗ (ihom P.2).obj Q.2)
            ((ihom Q.1).obj R.1 ⊗ (ihom Q.2).obj R.2)).inv ≫
          ((tensorμ P.1 P.2 ((ihom P.1).obj Q.1) ((ihom P.2).obj Q.2) ≫
              ((ihom.ev P.1).app Q.1 ⊗ₘ (ihom.ev P.2).app Q.2)) ▷
            ((ihom Q.1).obj R.1 ⊗ (ihom Q.2).obj R.2)) ≫
          (tensorμ Q.1 Q.2 ((ihom Q.1).obj R.1) ((ihom Q.2).obj R.2) ≫
            ((ihom.ev Q.1).app R.1 ⊗ₘ (ihom.ev Q.2).app R.2)) := by
      rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc]
      dsimp only [Functor.id_obj]
      rw [associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
        whisker_exchange_assoc, ← comp_whiskerRight_assoc,
        MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
        MonoidalClosed.whiskerLeft_curry_ihom_ev_app, comp_whiskerRight_assoc]
    rw [hR]
    -- Step 3: reassociate `tensorμ` and match both sides via `tensorμ_natural_left`
    have hL1 :
        (((α_ P.1 ((ihom P.1).obj Q.1) ((ihom Q.1).obj R.1)).inv ≫
            (ihom.ev P.1).app Q.1 ▷ (ihom Q.1).obj R.1 ≫ (ihom.ev Q.1).app R.1) ⊗ₘ
          ((α_ P.2 ((ihom P.2).obj Q.2) ((ihom Q.2).obj R.2)).inv ≫
            (ihom.ev P.2).app Q.2 ▷ (ihom Q.2).obj R.2 ≫ (ihom.ev Q.2).app R.2)) =
        ((α_ P.1 ((ihom P.1).obj Q.1) ((ihom Q.1).obj R.1)).inv ⊗ₘ
          (α_ P.2 ((ihom P.2).obj Q.2) ((ihom Q.2).obj R.2)).inv) ≫
        (((ihom.ev P.1).app Q.1 ▷ (ihom Q.1).obj R.1 ⊗ₘ
          (ihom.ev P.2).app Q.2 ▷ (ihom Q.2).obj R.2) ≫
        ((ihom.ev Q.1).app R.1 ⊗ₘ (ihom.ev Q.2).app R.2)) := by
      rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
    have hAssoc :
        (P.1 ⊗ P.2) ◁
            tensorμ ((ihom P.1).obj Q.1) ((ihom P.2).obj Q.2)
              ((ihom Q.1).obj R.1) ((ihom Q.2).obj R.2) ≫
          tensorμ P.1 P.2 ((ihom P.1).obj Q.1 ⊗ (ihom Q.1).obj R.1)
            ((ihom P.2).obj Q.2 ⊗ (ihom Q.2).obj R.2) ≫
          ((α_ P.1 ((ihom P.1).obj Q.1) ((ihom Q.1).obj R.1)).inv ⊗ₘ
            (α_ P.2 ((ihom P.2).obj Q.2) ((ihom Q.2).obj R.2)).inv) =
        (α_ (P.1 ⊗ P.2) ((ihom P.1).obj Q.1 ⊗ (ihom P.2).obj Q.2)
            ((ihom Q.1).obj R.1 ⊗ (ihom Q.2).obj R.2)).inv ≫
          (tensorμ P.1 P.2 ((ihom P.1).obj Q.1) ((ihom P.2).obj Q.2) ▷
            ((ihom Q.1).obj R.1 ⊗ (ihom Q.2).obj R.2)) ≫
          tensorμ (P.1 ⊗ (ihom P.1).obj Q.1) (P.2 ⊗ (ihom P.2).obj Q.2)
            ((ihom Q.1).obj R.1) ((ihom Q.2).obj R.2) := by
      have ht := congrArg ((α_ (P.1 ⊗ P.2) ((ihom P.1).obj Q.1 ⊗ (ihom P.2).obj Q.2)
        ((ihom Q.1).obj R.1 ⊗ (ihom Q.2).obj R.2)).inv ≫ · ≫
        ((α_ P.1 ((ihom P.1).obj Q.1) ((ihom Q.1).obj R.1)).inv ⊗ₘ
          (α_ P.2 ((ihom P.2).obj Q.2) ((ihom Q.2).obj R.2)).inv))
        (tensor_associativity P.1 P.2 ((ihom P.1).obj Q.1) ((ihom P.2).obj Q.2)
          ((ihom Q.1).obj R.1) ((ihom Q.2).obj R.2))
      simp only [Iso.inv_hom_id_assoc, Category.assoc, tensorHom_comp_tensorHom,
        Iso.hom_inv_id, id_tensorHom_id, Category.comp_id] at ht
      exact ht.symm
    calc
      (P.1 ⊗ P.2) ◁ tensorμ ((ihom P.1).obj Q.1) ((ihom P.2).obj Q.2)
          ((ihom Q.1).obj R.1) ((ihom Q.2).obj R.2) ≫
        tensorμ P.1 P.2 ((ihom P.1).obj Q.1 ⊗ (ihom Q.1).obj R.1)
          ((ihom P.2).obj Q.2 ⊗ (ihom Q.2).obj R.2) ≫
        (((α_ P.1 ((ihom P.1).obj Q.1) ((ihom Q.1).obj R.1)).inv ≫
            (ihom.ev P.1).app Q.1 ▷ (ihom Q.1).obj R.1 ≫ (ihom.ev Q.1).app R.1) ⊗ₘ
          ((α_ P.2 ((ihom P.2).obj Q.2) ((ihom Q.2).obj R.2)).inv ≫
            (ihom.ev P.2).app Q.2 ▷ (ihom Q.2).obj R.2 ≫ (ihom.ev Q.2).app R.2))
        = ((P.1 ⊗ P.2) ◁ tensorμ ((ihom P.1).obj Q.1) ((ihom P.2).obj Q.2)
              ((ihom Q.1).obj R.1) ((ihom Q.2).obj R.2) ≫
            tensorμ P.1 P.2 ((ihom P.1).obj Q.1 ⊗ (ihom Q.1).obj R.1)
              ((ihom P.2).obj Q.2 ⊗ (ihom Q.2).obj R.2) ≫
            ((α_ P.1 ((ihom P.1).obj Q.1) ((ihom Q.1).obj R.1)).inv ⊗ₘ
              (α_ P.2 ((ihom P.2).obj Q.2) ((ihom Q.2).obj R.2)).inv)) ≫
          (((ihom.ev P.1).app Q.1 ▷ (ihom Q.1).obj R.1 ⊗ₘ
            (ihom.ev P.2).app Q.2 ▷ (ihom Q.2).obj R.2) ≫
          ((ihom.ev Q.1).app R.1 ⊗ₘ (ihom.ev Q.2).app R.2)) := by
          rw [hL1]; simp only [Category.assoc]
      _ = (α_ (P.1 ⊗ P.2) ((ihom P.1).obj Q.1 ⊗ (ihom P.2).obj Q.2)
              ((ihom Q.1).obj R.1 ⊗ (ihom Q.2).obj R.2)).inv ≫
            (tensorμ P.1 P.2 ((ihom P.1).obj Q.1) ((ihom P.2).obj Q.2) ▷
              ((ihom Q.1).obj R.1 ⊗ (ihom Q.2).obj R.2)) ≫
            (tensorμ (P.1 ⊗ (ihom P.1).obj Q.1) (P.2 ⊗ (ihom P.2).obj Q.2)
              ((ihom Q.1).obj R.1) ((ihom Q.2).obj R.2) ≫
            ((ihom.ev P.1).app Q.1 ▷ (ihom Q.1).obj R.1 ⊗ₘ
              (ihom.ev P.2).app Q.2 ▷ (ihom Q.2).obj R.2)) ≫
            ((ihom.ev Q.1).app R.1 ⊗ₘ (ihom.ev Q.2).app R.2) := by
          rw [hAssoc]; simp only [Category.assoc]
      _ = _ := by
          rw [← tensorμ_natural_left]
          simp only [comp_whiskerRight, Category.assoc]
          dsimp only [Functor.id_obj]

private lemma self_graded_naturality_core
    {A₁ A₂ B₁ B₂ H : V}
    (mF : H ⟶ (ihom A₁).obj A₂) (mG : H ⟶ (ihom B₁).obj B₂)
    (η₁ : A₁ ⟶ B₁) (η₂ : A₂ ⟶ B₂)
    (hnat : (A₁ ◁ mF) ≫ (ihom.ev A₁).app A₂ ≫ η₂ =
      (η₁ ▷ H) ≫ (B₁ ◁ mG) ≫ (ihom.ev B₁).app B₂) :
    (β_ (𝟙_ V) H).hom ≫ (mF ⊗ₘ MonoidalClosed.curry' η₂) ≫ MonoidalClosed.comp A₁ A₂ B₂ =
      (MonoidalClosed.curry' η₁ ⊗ₘ mG) ≫ MonoidalClosed.comp A₁ B₁ B₂ := by
  have hl : (λ_ H).hom ≫ mF ≫ (ρ_ ((ihom A₁).obj A₂)).inv ≫ _ ◁ MonoidalClosed.curry' η₂ =
      (β_ (𝟙_ V) H).hom ≫ (mF ⊗ₘ MonoidalClosed.curry' η₂) := by
    rw [← rightUnitor_inv_comp_tensorHom, braiding_tensorUnit_left, Category.assoc]
  have hr : (λ_ H).hom ≫ mG ≫ (λ_ ((ihom B₁).obj B₂)).inv ≫ MonoidalClosed.curry' η₁ ▷ _ =
      MonoidalClosed.curry' η₁ ⊗ₘ mG := by
    rw [← leftUnitor_inv_comp_tensorHom, Iso.hom_inv_id_assoc]
  have hs : mF ≫ (ρ_ ((ihom A₁).obj A₂)).inv ≫ _ ◁ MonoidalClosed.curry' η₂ ≫
        MonoidalClosed.comp A₁ A₂ B₂ =
      mG ≫ (λ_ ((ihom B₁).obj B₂)).inv ≫ MonoidalClosed.curry' η₁ ▷ _ ≫
        MonoidalClosed.comp A₁ B₁ B₂ := by
    rw [MonoidalClosed.whiskerLeft_curry'_comp, Iso.inv_hom_id_assoc,
      MonoidalClosed.curry'_whiskerRight_comp, Iso.inv_hom_id_assoc]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_eq, Category.assoc,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre]
    have hx' : A₁ ◁ mG ≫ η₁ ▷ (ihom B₁).obj B₂ = (η₁ ▷ H) ≫ B₁ ◁ mG :=
      whisker_exchange η₁ mG
    refine hnat.trans ?_
    rw [← Category.assoc, ← hx', Category.assoc]
  calc
    (β_ (𝟙_ V) H).hom ≫ (mF ⊗ₘ MonoidalClosed.curry' η₂) ≫ MonoidalClosed.comp A₁ A₂ B₂ =
        ((λ_ H).hom ≫ mF ≫ (ρ_ ((ihom A₁).obj A₂)).inv ≫ _ ◁ MonoidalClosed.curry' η₂) ≫
          MonoidalClosed.comp A₁ A₂ B₂ := by
      simpa only [Category.assoc] using congrArg (· ≫ MonoidalClosed.comp A₁ A₂ B₂) hl.symm
    _ = (λ_ H).hom ≫ mG ≫ (λ_ ((ihom B₁).obj B₂)).inv ≫ MonoidalClosed.curry' η₁ ▷ _ ≫
          MonoidalClosed.comp A₁ B₁ B₂ := by
      simpa only [Category.assoc] using congrArg ((λ_ H).hom ≫ ·) hs
    _ = (MonoidalClosed.curry' η₁ ⊗ₘ mG) ≫ MonoidalClosed.comp A₁ B₁ B₂ := by
      simpa only [Category.assoc] using congrArg (· ≫ MonoidalClosed.comp A₁ B₁ B₂) hr

omit [SymmetricCategory V] in
private lemma self_forgetEnrichment_eq {X Y : V}
    {f g : ForgetEnrichment.of V X ⟶ ForgetEnrichment.of V Y}
    (h : (ForgetEnrichment.homTo V f : 𝟙_ V ⟶ (ihom X).obj Y) =
      (ForgetEnrichment.homTo V g : 𝟙_ V ⟶ (ihom X).obj Y)) :
    f = g :=
  congrArg (ForgetEnrichment.homOf V (X := X) (Y := Y)) h

omit [SymmetricCategory V] in
private lemma self_isIso_of_iso {X Y : V} (e : X ≅ Y) :
    IsIso (ForgetEnrichment.homOf V (X := X) (Y := Y) (MonoidalClosed.curry' e.hom)) :=
  ⟨⟨ForgetEnrichment.homOf V (X := Y) (Y := X) (MonoidalClosed.curry' e.inv), by
    apply self_forgetEnrichment_eq V
    simp only [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf,
      ForgetEnrichment.homTo_id, ForgetEnrichment.to_of, enrichedCategorySelf_comp,
      enrichedCategorySelf_id, Category.assoc, ← MonoidalClosed.curry'_comp, Iso.hom_inv_id,
      MonoidalClosed.curry'_id], by
    apply self_forgetEnrichment_eq V
    simp only [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf,
      ForgetEnrichment.homTo_id, ForgetEnrichment.to_of, enrichedCategorySelf_comp,
      enrichedCategorySelf_id, Category.assoc, ← MonoidalClosed.curry'_comp, Iso.inv_hom_id,
      MonoidalClosed.curry'_id]⟩⟩

omit [SymmetricCategory V] in
private lemma self_whiskerLeft_curry_ev_assoc {A B C D : V} (f : A ⊗ B ⟶ C) (g : C ⟶ D) :
    A ◁ MonoidalClosed.curry f ≫ (ihom.ev A).app C ≫ g = f ≫ g := by
  rw [← Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

omit [SymmetricCategory V] in
private lemma self_forget_comp_curry' {A B D : V} (f : A ⟶ B) (g : B ⟶ D) :
    ForgetEnrichment.homOf V (X := A) (Y := D) (MonoidalClosed.curry' (f ≫ g)) =
      ForgetEnrichment.homOf V (X := A) (Y := B) (MonoidalClosed.curry' f) ≫
        ForgetEnrichment.homOf V (X := B) (Y := D) (MonoidalClosed.curry' g) := by
  apply self_forgetEnrichment_eq V
  simp only [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf, ForgetEnrichment.to_of,
    MonoidalClosed.enrichedCategorySelf_comp, Category.assoc, ← MonoidalClosed.curry'_comp]

omit [SymmetricCategory V] in
private lemma self_forget_id_eq (A : V) :
    𝟙 (ForgetEnrichment.of V A) =
      ForgetEnrichment.homOf V (X := A) (Y := A) (MonoidalClosed.curry' (𝟙 A)) := by
  apply self_forgetEnrichment_eq V
  simp only [ForgetEnrichment.homTo_id, ForgetEnrichment.homTo_homOf, ForgetEnrichment.to_of,
    MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.curry'_id]

omit [SymmetricCategory V] in
private lemma self_forget_curry'_congr {A B : V} {f g : A ⟶ B} (h : f = g) :
    ForgetEnrichment.homOf V (X := A) (Y := B) (MonoidalClosed.curry' f) =
      ForgetEnrichment.homOf V (X := A) (Y := B) (MonoidalClosed.curry' g) := by
  subst h
  rfl

private lemma self_forget_tensorMor_curry'_aux {A₁ B₁ A₂ B₂ : V} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (λ_ (𝟙_ V)).inv ≫ (MonoidalClosed.curry' f ⊗ₘ MonoidalClosed.curry' g) ≫
        MonoidalClosed.curry
          (tensorμ A₁ A₂ ((ihom A₁).obj B₁) ((ihom A₂).obj B₂) ≫
            ((ihom.ev A₁).app B₁ ⊗ₘ (ihom.ev A₂).app B₂)) =
      MonoidalClosed.curry' (f ⊗ₘ g) := by
  apply MonoidalClosed.uncurry'_injective
  rw [MonoidalClosed.uncurry'_curry']
  dsimp only [MonoidalClosed.uncurry']
  rw [← cancel_epi (ρ_ (A₁ ⊗ A₂)).hom, Iso.hom_inv_id_assoc,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  have hμ :
      (A₁ ⊗ A₂) ◁ (MonoidalClosed.curry' f ⊗ₘ MonoidalClosed.curry' g) ≫
        tensorμ A₁ A₂ ((ihom A₁).obj B₁) ((ihom A₂).obj B₂) =
      tensorμ A₁ A₂ (𝟙_ V) (𝟙_ V) ≫
        (A₁ ◁ MonoidalClosed.curry' f ⊗ₘ A₂ ◁ MonoidalClosed.curry' g) :=
    tensorμ_natural_right A₁ A₂ _ _
  rw [reassoc_of% hμ, tensorHom_comp_tensorHom,
    MonoidalClosed.whiskerLeft_curry'_ihom_ev_app,
    MonoidalClosed.whiskerLeft_curry'_ihom_ev_app,
    ← tensorHom_comp_tensorHom]
  simp only [← Category.assoc]
  refine congrArg (· ≫ (f ⊗ₘ g)) ?_
  simp only [tensorμ, braiding_tensorUnit_right, Category.assoc]
  monoidal

private lemma self_forget_tensorMor_curry' {A₁ B₁ A₂ B₂ : V} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    ForgetEnrichment.tensorMor V (selfTensorEnrichedFunctor V)
        (ForgetEnrichment.homOf V (X := A₁) (Y := B₁) (MonoidalClosed.curry' f))
        (ForgetEnrichment.homOf V (X := A₂) (Y := B₂) (MonoidalClosed.curry' g)) =
      ForgetEnrichment.homOf V (X := A₁ ⊗ A₂) (Y := B₁ ⊗ B₂)
        (MonoidalClosed.curry' (f ⊗ₘ g)) := by
  rw [ForgetEnrichment.tensorMor_def, ForgetEnrichment.homTo_homOf,
    ForgetEnrichment.homTo_homOf]
  exact congrArg (ForgetEnrichment.homOf V (X := A₁ ⊗ A₂) (Y := B₁ ⊗ B₂))
    (self_forget_tensorMor_curry'_aux V f g)

private lemma self_forget_whiskerRight {A B : V} (f : A ⟶ B) (Z : V) :
    ForgetEnrichment.tensorMor V (selfTensorEnrichedFunctor V)
        (ForgetEnrichment.homOf V (X := A) (Y := B) (MonoidalClosed.curry' f))
        (𝟙 (ForgetEnrichment.of V Z)) =
      ForgetEnrichment.homOf V (X := A ⊗ Z) (Y := B ⊗ Z)
        (MonoidalClosed.curry' (f ▷ Z)) := by
  rw [self_forget_id_eq V Z]
  refine (self_forget_tensorMor_curry' V f (𝟙 Z)).trans ?_
  simp only [tensorHom_id]
  rfl

private lemma self_forget_whiskerLeft (W : V) {A B : V} (g : A ⟶ B) :
    ForgetEnrichment.tensorMor V (selfTensorEnrichedFunctor V)
        (𝟙 (ForgetEnrichment.of V W))
        (ForgetEnrichment.homOf V (X := A) (Y := B) (MonoidalClosed.curry' g)) =
      ForgetEnrichment.homOf V (X := W ⊗ A) (Y := W ⊗ B)
        (MonoidalClosed.curry' (W ◁ g)) := by
  rw [self_forget_id_eq V W]
  refine (self_forget_tensorMor_curry' V (𝟙 W) g).trans ?_
  simp only [id_tensorHom]
  rfl

private lemma self_tensorμ_eq_tensorδ {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] (A B D E : C) :
    tensorμ A D B E = tensorδ A B D E := by
  simp only [tensorμ, tensorδ, SymmetricCategory.braiding_swap_eq_inv_braiding]

private lemma self_tensorμ_assoc {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] (A₁ A₂ A₃ B₁ B₂ B₃ : C) :
    tensorμ (A₁ ⊗ A₂) A₃ (B₁ ⊗ B₂) B₃ ≫
        (tensorμ A₁ A₂ B₁ B₂ ▷ (A₃ ⊗ B₃)) ≫
        (α_ (A₁ ⊗ B₁) (A₂ ⊗ B₂) (A₃ ⊗ B₃)).hom =
      ((α_ A₁ A₂ A₃).hom ▷ ((B₁ ⊗ B₂) ⊗ B₃)) ≫
        ((A₁ ⊗ (A₂ ⊗ A₃)) ◁ (α_ B₁ B₂ B₃).hom) ≫
        tensorμ A₁ (A₂ ⊗ A₃) B₁ (B₂ ⊗ B₃) ≫
        ((A₁ ⊗ B₁) ◁ tensorμ A₂ A₃ B₂ B₃) := by
  have ht :
      (tensorδ A₁ A₂ B₁ B₂ ▷ (A₃ ⊗ B₃)) ≫
          tensorδ (A₁ ⊗ A₂) A₃ (B₁ ⊗ B₂) B₃ ≫ ((α_ A₁ A₂ A₃).hom ⊗ₘ (α_ B₁ B₂ B₃).hom) =
        (α_ (A₁ ⊗ B₁) (A₂ ⊗ B₂) (A₃ ⊗ B₃)).hom ≫
          ((A₁ ⊗ B₁) ◁ tensorδ A₂ A₃ B₂ B₃) ≫ tensorδ A₁ (A₂ ⊗ A₃) B₁ (B₂ ⊗ B₃) := by
    simpa only [self_tensorμ_eq_tensorδ] using tensor_associativity A₁ B₁ A₂ B₂ A₃ B₃
  have ht' :
      tensorμ (A₁ ⊗ A₂) A₃ (B₁ ⊗ B₂) B₃ ≫ (tensorμ A₁ A₂ B₁ B₂ ▷ (A₃ ⊗ B₃)) ≫
          (α_ (A₁ ⊗ B₁) (A₂ ⊗ B₂) (A₃ ⊗ B₃)).hom ≫
          ((A₁ ⊗ B₁) ◁ tensorδ A₂ A₃ B₂ B₃) ≫ tensorδ A₁ (A₂ ⊗ A₃) B₁ (B₂ ⊗ B₃) =
        (α_ A₁ A₂ A₃).hom ⊗ₘ (α_ B₁ B₂ B₃).hom := by
    rw [← ht]
    simp only [← comp_whiskerRight_assoc, tensorμ_tensorδ, id_whiskerRight,
      Category.id_comp, tensorμ_tensorδ_assoc]
  have hfin := congrArg (· ≫ tensorμ A₁ (A₂ ⊗ A₃) B₁ (B₂ ⊗ B₃) ≫
    ((A₁ ⊗ B₁) ◁ tensorμ A₂ A₃ B₂ B₃)) ht'
  simp only [Category.assoc, tensorδ_tensorμ_assoc, ← MonoidalCategory.whiskerLeft_comp,
    tensorδ_tensorμ, MonoidalCategory.whiskerLeft_id, Category.comp_id, tensorHom_def] at hfin
  exact hfin

/-- A symmetric monoidal closed category `V` is canonically a symmetric monoidal `V`-enriched
category over itself. -/
noncomputable scoped instance enrichedSymmetricMonoidalCategorySelf :
    EnrichedSymmetricMonoidalCategory V V where
  tensorObj := selfTensorEnrichedFunctor V
  tensorUnit := 𝟙_ V
  associator :=
    { app := fun P ↦ MonoidalClosed.curry' (α_ P.1.1 P.1.2 P.2).hom
      naturality := fun X Y ↦ by
        dsimp only [Center.ofBraided, Center.ofBraidedObj]
        let mL : (((ihom X.1.1).obj Y.1.1 ⊗ (ihom X.1.2).obj Y.1.2) ⊗ (ihom X.2).obj Y.2) ⟶
            ((ihom ((X.1.1 ⊗ X.1.2) ⊗ X.2)).obj ((Y.1.1 ⊗ Y.1.2) ⊗ Y.2)) :=
          (MonoidalClosed.curry
              (tensorμ X.1.1 X.1.2 ((ihom X.1.1).obj Y.1.1) ((ihom X.1.2).obj Y.1.2) ≫
                ((ihom.ev X.1.1).app Y.1.1 ⊗ₘ (ihom.ev X.1.2).app Y.1.2)) ⊗ₘ
              𝟙 ((ihom X.2).obj Y.2)) ≫
            MonoidalClosed.curry
              (tensorμ (X.1.1 ⊗ X.1.2) X.2 ((ihom (X.1.1 ⊗ X.1.2)).obj (Y.1.1 ⊗ Y.1.2))
                ((ihom X.2).obj Y.2) ≫
                ((ihom.ev (X.1.1 ⊗ X.1.2)).app (Y.1.1 ⊗ Y.1.2) ⊗ₘ (ihom.ev X.2).app Y.2))
        let mR : (((ihom X.1.1).obj Y.1.1 ⊗ (ihom X.1.2).obj Y.1.2) ⊗ (ihom X.2).obj Y.2) ⟶
            ((ihom (X.1.1 ⊗ (X.1.2 ⊗ X.2))).obj (Y.1.1 ⊗ (Y.1.2 ⊗ Y.2))) :=
          ((α_ ((ihom X.1.1).obj Y.1.1) ((ihom X.1.2).obj Y.1.2) ((ihom X.2).obj Y.2)).hom ≫
            (𝟙 ((ihom X.1.1).obj Y.1.1) ⊗ₘ
              MonoidalClosed.curry
                (tensorμ X.1.2 X.2 ((ihom X.1.2).obj Y.1.2) ((ihom X.2).obj Y.2) ≫
                  ((ihom.ev X.1.2).app Y.1.2 ⊗ₘ (ihom.ev X.2).app Y.2)))) ≫
            MonoidalClosed.curry
              (tensorμ X.1.1 (X.1.2 ⊗ X.2) ((ihom X.1.1).obj Y.1.1)
                ((ihom (X.1.2 ⊗ X.2)).obj (Y.1.2 ⊗ Y.2)) ≫
                ((ihom.ev X.1.1).app Y.1.1 ⊗ₘ
                  (ihom.ev (X.1.2 ⊗ X.2)).app (Y.1.2 ⊗ Y.2)))
        -- Step 1: reduce unit-graded naturality via `self_graded_naturality_core`
        change (β_ (𝟙_ V) (X ⟶[V] Y)).hom ≫
            (mL ⊗ₘ MonoidalClosed.curry' (α_ Y.1.1 Y.1.2 Y.2).hom) ≫
            MonoidalClosed.comp ((X.1.1 ⊗ X.1.2) ⊗ X.2) ((Y.1.1 ⊗ Y.1.2) ⊗ Y.2)
              (Y.1.1 ⊗ (Y.1.2 ⊗ Y.2)) =
          (MonoidalClosed.curry' (α_ X.1.1 X.1.2 X.2).hom ⊗ₘ mR) ≫
            MonoidalClosed.comp ((X.1.1 ⊗ X.1.2) ⊗ X.2) (X.1.1 ⊗ (X.1.2 ⊗ X.2))
              (Y.1.1 ⊗ (Y.1.2 ⊗ Y.2))
        refine self_graded_naturality_core V mL mR (α_ X.1.1 X.1.2 X.2).hom
          (α_ Y.1.1 Y.1.2 Y.2).hom ?_
        -- Step 2: evaluate both sides using `tensorμ` naturality and `self_tensorμ_assoc`
        dsimp only [mL, mR, Functor.id_obj]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
          MonoidalClosed.whiskerLeft_curry_ihom_ev_app, self_whiskerLeft_curry_ev_assoc]
        have hμL :
            ((X.1.1 ⊗ X.1.2) ⊗ X.2) ◁
                (MonoidalClosed.curry
                    (tensorμ X.1.1 X.1.2 ((ihom X.1.1).obj Y.1.1) ((ihom X.1.2).obj Y.1.2) ≫
                      ((ihom.ev X.1.1).app Y.1.1 ⊗ₘ (ihom.ev X.1.2).app Y.1.2)) ⊗ₘ
                  𝟙 ((ihom X.2).obj Y.2)) ≫
              tensorμ (X.1.1 ⊗ X.1.2) X.2 ((ihom (X.1.1 ⊗ X.1.2)).obj (Y.1.1 ⊗ Y.1.2))
                ((ihom X.2).obj Y.2) =
            tensorμ (X.1.1 ⊗ X.1.2) X.2 (((ihom X.1.1).obj Y.1.1) ⊗ ((ihom X.1.2).obj Y.1.2))
                ((ihom X.2).obj Y.2) ≫
              ((X.1.1 ⊗ X.1.2) ◁ MonoidalClosed.curry
                  (tensorμ X.1.1 X.1.2 ((ihom X.1.1).obj Y.1.1) ((ihom X.1.2).obj Y.1.2) ≫
                    ((ihom.ev X.1.1).app Y.1.1 ⊗ₘ (ihom.ev X.1.2).app Y.1.2)) ⊗ₘ
                X.2 ◁ 𝟙 ((ihom X.2).obj Y.2)) :=
          tensorμ_natural_right (X.1.1 ⊗ X.1.2) X.2 _ _
        have hμR :
            (X.1.1 ⊗ X.1.2 ⊗ X.2) ◁
                (𝟙 ((ihom X.1.1).obj Y.1.1) ⊗ₘ
                  MonoidalClosed.curry
                    (tensorμ X.1.2 X.2 ((ihom X.1.2).obj Y.1.2) ((ihom X.2).obj Y.2) ≫
                      ((ihom.ev X.1.2).app Y.1.2 ⊗ₘ (ihom.ev X.2).app Y.2))) ≫
              tensorμ X.1.1 (X.1.2 ⊗ X.2) ((ihom X.1.1).obj Y.1.1)
                ((ihom (X.1.2 ⊗ X.2)).obj (Y.1.2 ⊗ Y.2)) =
            tensorμ X.1.1 (X.1.2 ⊗ X.2) ((ihom X.1.1).obj Y.1.1)
                (((ihom X.1.2).obj Y.1.2) ⊗ ((ihom X.2).obj Y.2)) ≫
              (X.1.1 ◁ 𝟙 ((ihom X.1.1).obj Y.1.1) ⊗ₘ
                (X.1.2 ⊗ X.2) ◁ MonoidalClosed.curry
                  (tensorμ X.1.2 X.2 ((ihom X.1.2).obj Y.1.2) ((ihom X.2).obj Y.2) ≫
                    ((ihom.ev X.1.2).app Y.1.2 ⊗ₘ (ihom.ev X.2).app Y.2))) :=
          tensorμ_natural_right X.1.1 (X.1.2 ⊗ X.2) _ _
        rw [reassoc_of% hμL, reassoc_of% hμR,
          tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom,
          MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
          MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
        simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp]
        have hLsplit :
            (tensorμ X.1.1 X.1.2 ((ihom X.1.1).obj Y.1.1) ((ihom X.1.2).obj Y.1.2) ≫
                ((ihom.ev X.1.1).app Y.1.1 ⊗ₘ (ihom.ev X.1.2).app Y.1.2)) ⊗ₘ
              (ihom.ev X.2).app Y.2 =
            (tensorμ X.1.1 X.1.2 ((ihom X.1.1).obj Y.1.1) ((ihom X.1.2).obj Y.1.2) ▷
                (X.2 ⊗ (ihom X.2).obj Y.2)) ≫
              (((ihom.ev X.1.1).app Y.1.1 ⊗ₘ (ihom.ev X.1.2).app Y.1.2) ⊗ₘ
                (ihom.ev X.2).app Y.2) := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
        have hRsplit :
            (ihom.ev X.1.1).app Y.1.1 ⊗ₘ
              (tensorμ X.1.2 X.2 ((ihom X.1.2).obj Y.1.2) ((ihom X.2).obj Y.2) ≫
                ((ihom.ev X.1.2).app Y.1.2 ⊗ₘ (ihom.ev X.2).app Y.2)) =
            ((X.1.1 ⊗ (ihom X.1.1).obj Y.1.1) ◁
                tensorμ X.1.2 X.2 ((ihom X.1.2).obj Y.1.2) ((ihom X.2).obj Y.2)) ≫
              ((ihom.ev X.1.1).app Y.1.1 ⊗ₘ
                ((ihom.ev X.1.2).app Y.1.2 ⊗ₘ (ihom.ev X.2).app Y.2)) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
        rw [hLsplit, Category.assoc]
        dsimp only [Functor.id_obj]
        rw [associator_naturality, hRsplit]
        simp only [← Category.assoc]
        refine congrArg (· ≫ ((ihom.ev X.1.1).app Y.1.1 ⊗ₘ
          ((ihom.ev X.1.2).app Y.1.2 ⊗ₘ (ihom.ev X.2).app Y.2))) ?_
        simpa only [Category.assoc] using
          self_tensorμ_assoc X.1.1 X.1.2 X.2
            ((ihom X.1.1).obj Y.1.1) ((ihom X.1.2).obj Y.1.2) ((ihom X.2).obj Y.2) }
  leftUnitor :=
    { app := fun X ↦ MonoidalClosed.curry' (λ_ X).hom
      naturality := fun X Y ↦ by
        change (β_ (𝟙_ V) ((ihom X).obj Y)).hom ≫
            ((((λ_ ((ihom X).obj Y)).inv ≫
                (MonoidalClosed.curry (ρ_ (𝟙_ V)).hom ▷ ((ihom X).obj Y))) ≫
              MonoidalClosed.curry
                (tensorμ (𝟙_ V) X ((ihom (𝟙_ V)).obj (𝟙_ V)) ((ihom X).obj Y) ≫
                  ((ihom.ev (𝟙_ V)).app (𝟙_ V) ⊗ₘ (ihom.ev X).app Y))) ⊗ₘ
              MonoidalClosed.curry' (λ_ Y).hom) ≫
            MonoidalClosed.comp (𝟙_ V ⊗ X) (𝟙_ V ⊗ Y) Y =
          (MonoidalClosed.curry' (λ_ X).hom ⊗ₘ 𝟙 ((ihom X).obj Y)) ≫
            MonoidalClosed.comp (𝟙_ V ⊗ X) X Y
        refine self_graded_naturality_core V _ _ (λ_ X).hom (λ_ Y).hom ?_
        dsimp only [Functor.id_obj]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
          self_whiskerLeft_curry_ev_assoc]
        have hμ :
            (𝟙_ V ⊗ X) ◁
                (MonoidalClosed.curry (ρ_ (𝟙_ V)).hom ⊗ₘ 𝟙 ((ihom X).obj Y)) ≫
              tensorμ (𝟙_ V) X ((ihom (𝟙_ V)).obj (𝟙_ V)) ((ihom X).obj Y) =
            tensorμ (𝟙_ V) X (𝟙_ V) ((ihom X).obj Y) ≫
              (𝟙_ V ◁ MonoidalClosed.curry (ρ_ (𝟙_ V)).hom ⊗ₘ X ◁ 𝟙 ((ihom X).obj Y)) :=
          tensorμ_natural_right (𝟙_ V) X _ _
        rw [← tensorHom_id (MonoidalClosed.curry (ρ_ (𝟙_ V)).hom), reassoc_of% hμ,
          tensorHom_comp_tensorHom_assoc,
          MonoidalClosed.whiskerLeft_curry_ihom_ev_app, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, tensorHom_def, Category.assoc, leftUnitor_naturality]
        simp only [← Category.assoc]
        refine congrArg (· ≫ (ihom.ev X).app Y) ?_
        simp only [tensorμ, braiding_tensorUnit_right, Category.assoc]
        monoidal }
  rightUnitor :=
    { app := fun X ↦ MonoidalClosed.curry' (ρ_ X).hom
      naturality := fun X Y ↦ by
        change (β_ (𝟙_ V) ((ihom X).obj Y)).hom ≫
            ((((ρ_ ((ihom X).obj Y)).inv ≫
                (((ihom X).obj Y) ◁ MonoidalClosed.curry (ρ_ (𝟙_ V)).hom)) ≫
              MonoidalClosed.curry
                (tensorμ X (𝟙_ V) ((ihom X).obj Y) ((ihom (𝟙_ V)).obj (𝟙_ V)) ≫
                  ((ihom.ev X).app Y ⊗ₘ (ihom.ev (𝟙_ V)).app (𝟙_ V)))) ⊗ₘ
              MonoidalClosed.curry' (ρ_ Y).hom) ≫
            MonoidalClosed.comp (X ⊗ 𝟙_ V) (Y ⊗ 𝟙_ V) Y =
          (MonoidalClosed.curry' (ρ_ X).hom ⊗ₘ 𝟙 ((ihom X).obj Y)) ≫
            MonoidalClosed.comp (X ⊗ 𝟙_ V) X Y
        refine self_graded_naturality_core V _ _ (ρ_ X).hom (ρ_ Y).hom ?_
        dsimp only [Functor.id_obj]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
          self_whiskerLeft_curry_ev_assoc]
        have hμ :
            (X ⊗ 𝟙_ V) ◁
                (𝟙 ((ihom X).obj Y) ⊗ₘ MonoidalClosed.curry (ρ_ (𝟙_ V)).hom) ≫
              tensorμ X (𝟙_ V) ((ihom X).obj Y) ((ihom (𝟙_ V)).obj (𝟙_ V)) =
            tensorμ X (𝟙_ V) ((ihom X).obj Y) (𝟙_ V) ≫
              (X ◁ 𝟙 ((ihom X).obj Y) ⊗ₘ 𝟙_ V ◁ MonoidalClosed.curry (ρ_ (𝟙_ V)).hom) :=
          tensorμ_natural_right X (𝟙_ V) _ _
        rw [← id_tensorHom (X := (ihom X).obj Y), reassoc_of% hμ,
          tensorHom_comp_tensorHom_assoc,
          MonoidalClosed.whiskerLeft_curry_ihom_ev_app, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, tensorHom_def', Category.assoc, rightUnitor_naturality]
        simp only [← Category.assoc]
        refine congrArg (· ≫ (ihom.ev X).app Y) ?_
        simp only [tensorμ, braiding_tensorUnit_left, Category.assoc]
        monoidal }
  isIso_associator X Y Z := by
    rw [unitGradedApp_def]
    dsimp only [selfTensorEnrichedFunctor_obj]
    exact self_isIso_of_iso V (α_ X Y Z)
  isIso_leftUnitor X := by
    rw [unitGradedApp_def]
    dsimp only [selfTensorEnrichedFunctor_obj]
    exact self_isIso_of_iso V (λ_ X)
  isIso_rightUnitor X := by
    rw [unitGradedApp_def]
    dsimp only [selfTensorEnrichedFunctor_obj]
    exact self_isIso_of_iso V (ρ_ X)
  pentagon W X Y Z := by
    have h := self_forget_curry'_congr V (MonoidalCategory.pentagon W X Y Z)
    rw [self_forget_comp_curry' V, self_forget_comp_curry' V, self_forget_comp_curry' V,
      ← self_forget_whiskerRight V, ← self_forget_whiskerLeft V] at h
    exact h
  triangle X Y := by
    have h := self_forget_curry'_congr V (MonoidalCategory.triangle X Y)
    rw [self_forget_comp_curry' V, ← self_forget_whiskerLeft V,
      ← self_forget_whiskerRight V] at h
    exact h
  braiding :=
    { app := fun P ↦ MonoidalClosed.curry' (β_ P.1 P.2).hom
      naturality := fun X Y ↦ by
        change (β_ (𝟙_ V) (((ihom X.1).obj Y.1) ⊗ ((ihom X.2).obj Y.2))).hom ≫
            (MonoidalClosed.curry
                (tensorμ X.1 X.2 ((ihom X.1).obj Y.1) ((ihom X.2).obj Y.2) ≫
                  ((ihom.ev X.1).app Y.1 ⊗ₘ (ihom.ev X.2).app Y.2)) ⊗ₘ
              MonoidalClosed.curry' (β_ Y.1 Y.2).hom) ≫
            MonoidalClosed.comp (X.1 ⊗ X.2) (Y.1 ⊗ Y.2) (Y.2 ⊗ Y.1) =
          (MonoidalClosed.curry' (β_ X.1 X.2).hom ⊗ₘ
            ((β_ ((ihom X.1).obj Y.1) ((ihom X.2).obj Y.2)).hom ≫
              MonoidalClosed.curry
                (tensorμ X.2 X.1 ((ihom X.2).obj Y.2) ((ihom X.1).obj Y.1) ≫
                  ((ihom.ev X.2).app Y.2 ⊗ₘ (ihom.ev X.1).app Y.1)))) ≫
            MonoidalClosed.comp (X.1 ⊗ X.2) (X.2 ⊗ X.1) (Y.2 ⊗ Y.1)
        refine self_graded_naturality_core V _ _ (β_ X.1 X.2).hom (β_ Y.1 Y.2).hom ?_
        dsimp only [Functor.id_obj]
        simp only [Category.assoc, self_whiskerLeft_curry_ev_assoc,
          MonoidalClosed.whiskerLeft_curry_ihom_ev_app, MonoidalCategory.whiskerLeft_comp]
        rw [braiding_naturality]
        have hbr :
            tensorμ X.1 X.2 ((ihom X.1).obj Y.1) ((ihom X.2).obj Y.2) ≫
              (β_ (X.1 ⊗ (ihom X.1).obj Y.1) (X.2 ⊗ (ihom X.2).obj Y.2)).hom =
            ((β_ X.1 X.2).hom ⊗ₘ (β_ ((ihom X.1).obj Y.1) ((ihom X.2).obj Y.2)).hom) ≫
              tensorμ X.2 X.1 ((ihom X.2).obj Y.2) ((ihom X.1).obj Y.1) := by
          simp [tensorμ,
            SymmetricCategory.braiding_swap_eq_inv_braiding ((ihom X.1).obj Y.1) X.2,
            SymmetricCategory.braiding_swap_eq_inv_braiding ((ihom X.2).obj Y.2) X.1,
            tensorHom_def]
        rw [reassoc_of% hbr, tensorHom_def, Category.assoc] }
  isIso_braiding X Y := by
    rw [unitGradedApp_def]
    exact self_isIso_of_iso V (β_ X Y)
  hexagon_forward X Y Z := by
    have h := self_forget_curry'_congr V (BraidedCategory.hexagon_forward X Y Z)
    rw [self_forget_comp_curry' V, self_forget_comp_curry' V, self_forget_comp_curry' V,
      self_forget_comp_curry' V, ← self_forget_whiskerRight V,
      ← self_forget_whiskerLeft V] at h
    exact h
  symmetry X Y := by
    have h := self_forget_curry'_congr V (SymmetricCategory.symmetry X Y)
    rw [self_forget_comp_curry' V, ← self_forget_id_eq V] at h
    exact h

end Self

end MonoidalClosed

section Witnesses

attribute [local instance] MonoidalClosed.enrichedCategorySelf
  MonoidalClosed.enrichedSymmetricMonoidalCategorySelf

/-- Every symmetric monoidal closed category `V` is a symmetric monoidal `V`-enriched category
over itself. -/
@[expose, instance_reducible]
noncomputable def EnrichedSymmetricMonoidalCategory.selfEnrichment
    (V : Type v) [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V] [MonoidalClosed V] :
    EnrichedSymmetricMonoidalCategory V V :=
  MonoidalClosed.enrichedSymmetricMonoidalCategorySelf V

/-- Concrete `[Nontrivial]` witness on `Type 0`: `Type 0` is a symmetric monoidal
`(Type 0)`-enriched category, and transporting along the commutative writer monad
`writerTypeMonad ℕ` produces a `[Nontrivial]` symmetric monoidal `(Type 0)`-enriched category
whose unit-induced functor sends `Bool ⊗ Bool` to `Bool × Bool` with distinct elements
`(true, false) ≠ (false, true)`. -/
theorem EnrichedSymmetricMonoidalCategory.typeZero_writerNat_nontrivial :
    let : (Monad.writerTypeMonad ℕ).toFunctor.LaxBraided :=
      (Monad.writerRightStrength ℕ).laxBraided Monad.isCommutative_writerRightStrength_nat
    let : EnrichedSymmetricMonoidalCategory (Type 0)
        (TransportEnrichment (Monad.writerTypeMonad ℕ).toFunctor (Type 0)) :=
      Monad.transportEnrichedSymmetricMonoidalCategory
        Monad.isCommutative_writerRightStrength_nat (Type 0)
    Nontrivial (Bool ⊗ Bool) ∧
      ((Monad.unitEnrichedFunctor (Monad.writerRightStrength ℕ)
          Monad.isCommutative_writerRightStrength_nat (Type 0)).forget.obj
        (ForgetEnrichment.of (Type 0) (Bool ⊗ Bool))) =
        ForgetEnrichment.of (Type 0) (Bool × Bool) := by
  refine ⟨⟨⟨(true, false), (false, true), ?_⟩⟩, rfl⟩
  intro h
  injection h with h1
  cases h1

end Witnesses

end SelfEnrichmentAndWitnesses

end CategoryTheory
