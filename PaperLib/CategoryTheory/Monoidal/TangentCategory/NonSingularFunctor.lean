/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.TangentCategory.NonSingularLift
public import PaperLib.CategoryTheory.Monad.Idempotent.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Non-Singular Equalizer Endofunctor on Lifts and Monad Refutation

This module constructs the **non-singular equalizer endofunctor** on `Lift C` for a tangent
category `C` admitting `T`-equalizers of `(liftIdemp E, freeIdemp E)` (`HasNonSingularEqualizers`),
following MacAdam (Ch. 2, §2.3), together with explicit witnesses in `AddCommGrpCat.{u}`
refuting the claim that this endofunctor forms an idempotent monad on `Lift C`.

## Main declarations

* `CategoryTheory.TangentCategory.Lift.HasNonSingularEqualizers`,
  `CategoryTheory.TangentCategory.Lift.hasNonSingularEqualizersOfHasEqualizers`,
  `CategoryTheory.TangentCategory.Lift.nonSingularObj`,
  `CategoryTheory.TangentCategory.Lift.nonSingularIncl`,
  `CategoryTheory.TangentCategory.Lift.nonSingularEqualizerFork`,
  `CategoryTheory.TangentCategory.Lift.isLimitNonSingularEqualizerForkIter`,
  `CategoryTheory.TangentCategory.Lift.isLimitNonSingularEqualizerFork`,
  `CategoryTheory.TangentCategory.Lift.isNonSingular_nonSingularObj`,
  `CategoryTheory.TangentCategory.Lift.nonSingularMap`: chosen `T`-equalizer objects and lifts
  in `(free C).obj E.A`.
* `CategoryTheory.TangentCategory.Lift.nonSingularFunctor`,
  `CategoryTheory.TangentCategory.Lift.nonSingularUnit`,
  `CategoryTheory.TangentCategory.Lift.isIso_nonSingularUnit_app_iff`,
  `CategoryTheory.TangentCategory.Lift.nonSingularMult`,
  `CategoryTheory.TangentCategory.Lift.nonSingularMult_left_unit`,
  `CategoryTheory.TangentCategory.Lift.nonSingularMult_assoc`,
  `CategoryTheory.TangentCategory.Lift.nonSingularFunctor_map_unit_of_isNonSingular`,
  `CategoryTheory.TangentCategory.Lift.nonSingularMult_right_unit_iff`,
  `CategoryTheory.TangentCategory.Lift.preservesLimitsOfShape_nonSingularFunctor`,
  `CategoryTheory.TangentCategory.Lift.preservesFiniteLimits_nonSingularFunctor`: the equalizer
  endofunctor `Lift C ⥤ Lift C`, its unit and inverse-unit multiplication candidate (satisfying left
  unit and associativity, and right unit on non-singular lifts), and finite-limit preservation.
* `CategoryTheory.TangentCategory.Lift.freeLiftInt`,
  `CategoryTheory.TangentCategory.Lift.isNonSingular_freeLiftInt`,
  `CategoryTheory.TangentCategory.Lift.isNonSingular_trivialLiftInt`,
  `CategoryTheory.TangentCategory.Lift.freeLiftInt_a_ne_zero`,
  `CategoryTheory.TangentCategory.Lift.zeroLiftInt`,
  `CategoryTheory.TangentCategory.Lift.not_isNonSingular_zeroLiftInt`,
  `CategoryTheory.TangentCategory.Lift.hasNonSingularEqualizersAddCommGrpCat`,
  `CategoryTheory.TangentCategory.Lift.nonempty_iso_nonSingularObj_zeroLiftInt`,
  `CategoryTheory.TangentCategory.Lift.id_ne_zero_nonSingularObj_zeroLiftInt`,
  `CategoryTheory.TangentCategory.Lift.hom_f_eq_zero_of_zeroLiftInt`,
  `CategoryTheory.TangentCategory.Lift.nonSingularFunctor_map_nonSingularUnit_zeroLiftInt_ne`,
  `CategoryTheory.TangentCategory.Lift.not_exists_monad_nonSingularFunctor`,
  `CategoryTheory.TangentCategory.Lift.not_exists_idempotentMonad_nonSingularObj_iso`: positive and
  negative witnesses in `AddCommGrpCat.{u}` and formal refutations of the idempotent-monad claim.

## References

* J. Grabowski and M. Rotkiewicz, *Higher vector bundles and multi-graded symplectic manifolds*,
  J. Geom. Phys. 59 (2009), 1285–1305.
* J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Appl. Categ. Structures 22 (2014), 331–417.
* B. MacAdam, *Vector Bundles in Tangent Categories* (Ch. 2, §2.3: non-singular lifts).
-/

public section

universe w' w v u

namespace CategoryTheory.TangentCategory.Lift

open Limits
open PaperLib.CategoryTheory.Functor (iter iterOneIso iterSuccIso')

section IterConeHelpers

variable {C : Type u} [Category.{v} C] [TangentCategory C]

private noncomputable def isLimitIterZeroEquiv {J : Type w} [Category.{w'} J] {D : J ⥤ C}
    (c : Cone D) :
    IsLimit ((iter T 0).mapCone c) ≃ IsLimit c :=
  IsLimit.equivOfNatIsoOfIso
    (Functor.rightUnitor D) ((iter T 0).mapCone c) c
    (Cone.ext (Iso.refl c.pt) fun j ↦ by dsimp; simp)

private noncomputable def isLimitIterOneEquiv {J : Type w} [Category.{w'} J] {D : J ⥤ C}
    (c : Cone D) :
    IsLimit ((iter T 1).mapCone c) ≃ IsLimit (T.mapCone c) :=
  IsLimit.equivOfNatIsoOfIso
    (Functor.isoWhiskerLeft D (iterOneIso T)) ((iter T 1).mapCone c) (T.mapCone c)
    (Cone.ext ((iterOneIso T).app c.pt) fun j ↦ by
      have h := (iterOneIso T).hom.naturality (c.π.app j)
      dsimp at h ⊢
      exact h)

private noncomputable def isLimitIterSuccEquiv {J : Type w} [Category.{w'} J] {D : J ⥤ C}
    (c : Cone D) (k : ℕ) :
    IsLimit ((iter T (k + 1)).mapCone c) ≃ IsLimit ((iter T k).mapCone (T.mapCone c)) :=
  IsLimit.equivOfNatIsoOfIso
    (Functor.isoWhiskerLeft D (iterSuccIso' T k))
    ((iter T (k + 1)).mapCone c)
    ((iter T k).mapCone (T.mapCone c))
    (Cone.ext ((iterSuccIso' T k).app c.pt) fun j ↦ by
      have h := (iterSuccIso' T k).hom.naturality (c.π.app j)
      dsimp at h ⊢
      exact h)

private theorem naturalIdempotent_map_free_eq {E F : Lift C} (φ : E ⟶ F) :
    T.map φ.f ≫ liftIdemp F = liftIdemp E ≫ T.map φ.f := by
  rw [liftIdemp_def, liftIdemp_def, ← T.map_comp, ← T.map_comp]
  have hnat := congrArg WeakComonad.Coalgebra.Hom.f ((naturalIdempotent C).naturality φ)
  change φ.f ≫ ((naturalIdempotent C).app F).f = ((naturalIdempotent C).app E).f ≫ φ.f at hnat
  exact congrArg T.map hnat

private theorem freeIdemp_naturality {E F : Lift C} (φ : E ⟶ F) :
    T.map φ.f ≫ freeIdemp F = freeIdemp E ≫ T.map φ.f := by
  rw [freeIdemp_eq, freeIdemp_eq]
  have hp := p.naturality φ.f
  have hz := zero.naturality φ.f
  dsimp at hp hz
  rw [← Category.assoc, hp, Category.assoc, hz, Category.assoc]

end IterConeHelpers

section EqualizerFunctor

variable (C : Type u) [Category.{v} C] [TangentCategory C]

/-- Existence of `T`-equalizers of `(liftIdemp E, freeIdemp E)` in `C` for every lift `E`, meaning
a chosen fork `equalizerFork E` whose image under every iterate `iter T k` is a limit cone in `C`.
-/
class HasNonSingularEqualizers where
  /-- Chosen equalizer fork for `(liftIdemp E, freeIdemp E)` in `C`. -/
  equalizerFork (E : Lift C) : Fork (liftIdemp E) (freeIdemp E)
  /-- Every iterate `iter T k` maps `equalizerFork E` to a limit cone in `C`. -/
  isLimitIter (E : Lift C) (k : ℕ) : IsLimit ((iter T k).mapCone (equalizerFork E))

/-- Any tangent category with equalizers preserved by all iterates `iter T k` admits non-singular
equalizers. -/
@[expose, instance_reducible]
noncomputable def hasNonSingularEqualizersOfHasEqualizers [HasEqualizers C]
    [∀ k : ℕ, PreservesLimitsOfShape WalkingParallelPair (iter (T (C := C)) k)] :
    HasNonSingularEqualizers C where
  equalizerFork E := Fork.ofι (equalizer.ι (liftIdemp E) (freeIdemp E))
    (equalizer.condition (liftIdemp E) (freeIdemp E))
  isLimitIter E k :=
    isLimitOfPreserves (iter (T (C := C)) k) (equalizerIsEqualizer (liftIdemp E) (freeIdemp E))

variable {C}

private noncomputable def isLimitNonSingularForkBase [HasNonSingularEqualizers C] (E : Lift C) :
    IsLimit (HasNonSingularEqualizers.equalizerFork E) :=
  isLimitIterZeroEquiv _ (HasNonSingularEqualizers.isLimitIter E 0)

private noncomputable def isLimitEqualizerForkIter [HasNonSingularEqualizers C] (E : Lift C)
    (k : ℕ) :
    IsLimit (Fork.ofι ((iter T k).map (HasNonSingularEqualizers.equalizerFork E).ι)
      (by simp only [← Functor.map_comp, Fork.condition]) :
      Fork ((iter T k).map (liftIdemp E)) ((iter T k).map (freeIdemp E))) :=
  (isLimitMapConeForkEquiv (iter T k) (HasNonSingularEqualizers.equalizerFork E).condition)
    (IsLimit.equivIsoLimit
      ((Cone.functoriality _ (iter T k)).mapIso
        (Fork.isoForkOfι (HasNonSingularEqualizers.equalizerFork E)))
      (HasNonSingularEqualizers.isLimitIter E k))

private def nonSingularParallelPairIso (E : Lift C) :
    parallelPair ((free C).map (((naturalIdempotent C).app E).f))
        ((naturalIdempotent C).app ((free C).obj E.A)) ⋙ forget C ≅
      parallelPair (liftIdemp E) (freeIdemp E) :=
  parallelPair.ext (Iso.refl (T.obj E.A)) (Iso.refl (T.obj E.A))
    (by simp [liftIdemp_def]) (by simp [freeIdemp_def])

private noncomputable def equalizerConeOverForget [HasNonSingularEqualizers C] (E : Lift C) :
    Cone (parallelPair ((free C).map (((naturalIdempotent C).app E).f))
        ((naturalIdempotent C).app ((free C).obj E.A)) ⋙ forget C) :=
  (Cone.postcompose (nonSingularParallelPairIso E).inv).obj
    (HasNonSingularEqualizers.equalizerFork E)

private noncomputable def isLimitEqualizerConeOverForgetIter [HasNonSingularEqualizers C]
    (E : Lift C) (k : ℕ) :
    IsLimit ((iter T k).mapCone (equalizerConeOverForget E)) :=
  (IsLimit.equivOfNatIsoOfIso
    (Functor.isoWhiskerRight (nonSingularParallelPairIso E) (iter T k))
    ((iter T k).mapCone (equalizerConeOverForget E))
    ((iter T k).mapCone (HasNonSingularEqualizers.equalizerFork E))
    (Cone.ext (Iso.refl _) fun j ↦ by
      cases j <;>
        (change (iter T k).map ((HasNonSingularEqualizers.equalizerFork E).π.app _ ≫ 𝟙 _) ≫
            (iter T k).map (𝟙 _) =
          𝟙 _ ≫ (iter T k).map ((HasNonSingularEqualizers.equalizerFork E).π.app _);
         rw [Category.comp_id, (iter T k).map_id, Category.comp_id, Category.id_comp]))).symm
    (HasNonSingularEqualizers.isLimitIter E k)

private noncomputable def liftedEqualizerCone [HasNonSingularEqualizers C] (E : Lift C) :
    Cone (parallelPair ((free C).map (((naturalIdempotent C).app E).f))
      ((naturalIdempotent C).app ((free C).obj E.A))) :=
  liftCone _ (equalizerConeOverForget E)
    (isLimitIterOneEquiv _ (isLimitEqualizerConeOverForgetIter E 1))
    (isLimitIterOneEquiv _ (isLimitIterSuccEquiv _ 1 (isLimitEqualizerConeOverForgetIter E 2)))

/-- The chosen equalizer lift `(F_E, l_E)` of `(free.map e_E, e_{F(E)})` inside `(free C).obj E.A`.
-/
noncomputable def nonSingularObj [HasNonSingularEqualizers C] (E : Lift C) : Lift C :=
  (liftedEqualizerCone E).pt

/-- The underlying object of `nonSingularObj E` is the cone point of `equalizerFork E`. -/
@[simp]
theorem nonSingularObj_A [HasNonSingularEqualizers C] (E : Lift C) :
    (nonSingularObj E).A = (HasNonSingularEqualizers.equalizerFork E).pt := by
  rfl

/-- The equalizer inclusion `nonSingularObj E ⟶ (free C).obj E.A` in `Lift C`. -/
noncomputable def nonSingularIncl [HasNonSingularEqualizers C] (E : Lift C) :
    nonSingularObj E ⟶ (free C).obj E.A :=
  (liftedEqualizerCone E).π.app WalkingParallelPair.zero

/-- The underlying morphism of `nonSingularIncl E` is `(equalizerFork E).ι`. -/
@[simp]
theorem nonSingularIncl_f [HasNonSingularEqualizers C] (E : Lift C) :
    (nonSingularIncl E).f =
      eqToHom (nonSingularObj_A E) ≫ (HasNonSingularEqualizers.equalizerFork E).ι := by
  change (HasNonSingularEqualizers.equalizerFork E).π.app .zero ≫ 𝟙 (T.obj E.A) =
    eqToHom (nonSingularObj_A E) ≫ (HasNonSingularEqualizers.equalizerFork E).ι
  have h1 : (HasNonSingularEqualizers.equalizerFork E).π.app .zero ≫ 𝟙 (T.obj E.A) =
      (HasNonSingularEqualizers.equalizerFork E).ι := Category.comp_id _
  exact h1.trans (Category.id_comp _).symm

/-- The equalizer condition for `nonSingularIncl E` in `Lift C`. -/
@[reassoc]
theorem nonSingularIncl_condition [HasNonSingularEqualizers C] (E : Lift C) :
    nonSingularIncl E ≫ (free C).map (((naturalIdempotent C).app E).f) =
      nonSingularIncl E ≫ (naturalIdempotent C).app ((free C).obj E.A) :=
  ((liftedEqualizerCone E).w WalkingParallelPairHom.left).trans
    ((liftedEqualizerCone E).w WalkingParallelPairHom.right).symm

/-- The equalizer fork `nonSingularObj E ⟶ (free C).obj E.A ⇉ (free C).obj E.A` in `Lift C`. -/
@[expose]
noncomputable def nonSingularEqualizerFork [HasNonSingularEqualizers C] (E : Lift C) :
    Fork ((free C).map (((naturalIdempotent C).app E).f))
      ((naturalIdempotent C).app ((free C).obj E.A)) :=
  Fork.ofι (nonSingularIncl E) (nonSingularIncl_condition E)

/-- Definitional characterization of `Lift.nonSingularEqualizerFork`. -/
theorem nonSingularEqualizerFork_def [HasNonSingularEqualizers C] (E : Lift C) :
    nonSingularEqualizerFork E = Fork.ofι (nonSingularIncl E) (nonSingularIncl_condition E) := rfl

/-- The cone point of `nonSingularEqualizerFork E` is `nonSingularObj E`. -/
@[simp]
theorem nonSingularEqualizerFork_pt [HasNonSingularEqualizers C] (E : Lift C) :
    (nonSingularEqualizerFork E).pt = nonSingularObj E := rfl

/-- The equalizer inclusion of `nonSingularEqualizerFork E` is `nonSingularIncl E`. -/
@[simp]
theorem nonSingularEqualizerFork_ι [HasNonSingularEqualizers C] (E : Lift C) :
    (nonSingularEqualizerFork E).ι = nonSingularIncl E := rfl

private noncomputable def nonSingularEqualizerForkIsoLifted [HasNonSingularEqualizers C]
    (E : Lift C) : nonSingularEqualizerFork E ≅ liftedEqualizerCone E :=
  Cone.ext (Iso.refl (nonSingularObj E)) fun j ↦ by
    cases j
    · exact (Category.id_comp _).symm
    · exact ((liftedEqualizerCone E).w WalkingParallelPairHom.left).trans
        (Category.id_comp ((liftedEqualizerCone E).π.app WalkingParallelPair.one)).symm

/-- For every `k : ℕ`, `(iter (tangentEndofunctor C) k).mapCone (nonSingularEqualizerFork E)` is a
limit cone in `Lift C`. -/
@[expose]
noncomputable def isLimitNonSingularEqualizerForkIter [HasNonSingularEqualizers C] (E : Lift C)
    (k : ℕ) :
    IsLimit ((iter (tangentEndofunctor C) k).mapCone (nonSingularEqualizerFork E)) :=
  let pairIso :
      parallelPair ((free C).map (((naturalIdempotent C).app E).f))
          ((naturalIdempotent C).app ((free C).obj E.A)) ⋙ forget C ≅
        parallelPair (liftIdemp E) (freeIdemp E) :=
    parallelPair.ext (Iso.refl (T.obj E.A)) (Iso.refl (T.obj E.A))
      (by simp [liftIdemp_def]) (by simp [freeIdemp_def])
  let coneForget :
      Cone (parallelPair ((free C).map (((naturalIdempotent C).app E).f))
          ((naturalIdempotent C).app ((free C).obj E.A)) ⋙ forget C) :=
    (Cone.postcompose pairIso.inv).obj (HasNonSingularEqualizers.equalizerFork E)
  let mkLimForget : ∀ m : ℕ, IsLimit ((iter T m).mapCone coneForget) := fun m ↦
    (IsLimit.equivOfNatIsoOfIso
      (Functor.isoWhiskerRight pairIso (iter T m))
      ((iter T m).mapCone coneForget)
      ((iter T m).mapCone (HasNonSingularEqualizers.equalizerFork E))
      (Cone.ext (Iso.refl _) fun j ↦ by
        cases j <;>
          (change (iter T m).map ((HasNonSingularEqualizers.equalizerFork E).π.app _ ≫ 𝟙 _) ≫
              (iter T m).map (𝟙 _) =
            𝟙 _ ≫ (iter T m).map ((HasNonSingularEqualizers.equalizerFork E).π.app _);
           rw [Category.comp_id, (iter T m).map_id, Category.comp_id, Category.id_comp]))).symm
      (HasNonSingularEqualizers.isLimitIter E m)
  let coneIso : coneForget ≅ (forget C).mapCone (nonSingularEqualizerFork E) :=
    Cone.ext (eqToIso (nonSingularObj_A E).symm) fun j ↦ by
      cases j
      · have h0 : ((forget C).mapCone (nonSingularEqualizerFork E)).π.app .zero =
            (nonSingularIncl E).f := rfl
        have hl : (HasNonSingularEqualizers.equalizerFork E).π.app .zero ≫ 𝟙 (T.obj E.A) =
            (HasNonSingularEqualizers.equalizerFork E).ι := Category.comp_id _
        have hr : eqToHom (nonSingularObj_A E).symm ≫ (nonSingularIncl E).f =
            (HasNonSingularEqualizers.equalizerFork E).ι := by
          simp [nonSingularIncl_f]
        exact hl.trans hr.symm
      · have hw := (nonSingularEqualizerFork E).w WalkingParallelPairHom.left
        have h0 : ((forget C).mapCone (nonSingularEqualizerFork E)).π.app .one =
            ((nonSingularEqualizerFork E).π.app .zero ≫
              (free C).map (((naturalIdempotent C).app E).f)).f :=
          congrArg WeakComonad.Coalgebra.Hom.f hw.symm
        have hfork := (HasNonSingularEqualizers.equalizerFork E).w WalkingParallelPairHom.left
        have hl : (HasNonSingularEqualizers.equalizerFork E).π.app .one ≫ 𝟙 (T.obj E.A) =
            (HasNonSingularEqualizers.equalizerFork E).ι ≫ liftIdemp E :=
          (Category.comp_id _).trans hfork.symm
        have hr : eqToHom (nonSingularObj_A E).symm ≫
            ((forget C).mapCone (nonSingularEqualizerFork E)).π.app .one =
            (HasNonSingularEqualizers.equalizerFork E).ι ≫ liftIdemp E := by
          rw [h0]
          change eqToHom (nonSingularObj_A E).symm ≫
            ((nonSingularIncl E).f ≫ T.map (((naturalIdempotent C).app E).f)) =
            (HasNonSingularEqualizers.equalizerFork E).ι ≫ liftIdemp E
          simp [nonSingularIncl_f]
        exact hl.trans hr.symm
  isLimitTangentEndofunctorIterMapCone (nonSingularEqualizerFork E) k
    (IsLimit.equivIsoLimit ((Cone.functoriality _ (iter T k)).mapIso coneIso) (mkLimForget k))
    (IsLimit.equivIsoLimit
      ((Cone.functoriality _ (iter T (k + 1))).mapIso coneIso) (mkLimForget (k + 1)))

/-- `nonSingularEqualizerFork E` is a limit fork in `Lift C`. -/
@[expose]
noncomputable def isLimitNonSingularEqualizerFork [HasNonSingularEqualizers C] (E : Lift C) :
    IsLimit (nonSingularEqualizerFork E) :=
  IsLimit.equivOfNatIsoOfIso
    (Functor.rightUnitor _)
    ((iter (tangentEndofunctor C) 0).mapCone (nonSingularEqualizerFork E))
    (nonSingularEqualizerFork E)
    (Cone.ext (Iso.refl (nonSingularObj E)) fun j ↦ by
      have hl : ((iter (tangentEndofunctor C) 0).mapCone (nonSingularEqualizerFork E)).π.app j ≫
          (Functor.rightUnitor _).hom.app j = (nonSingularEqualizerFork E).π.app j :=
        Category.comp_id _
      exact hl.trans (Category.id_comp _).symm)
    (isLimitNonSingularEqualizerForkIter E 0)

/-- Every equalizer lift `nonSingularObj E` is non-singular (as a `T`-equalizer of free lifts). -/
theorem isNonSingular_nonSingularObj [HasNonSingularEqualizers C] (E : Lift C) :
    (nonSingularObj E).IsNonSingular :=
  isNonSingular_liftCone (fun | .zero => isNonSingular_free E.A | .one => isNonSingular_free E.A)
    _ _ _ (fun k ↦ ⟨isLimitEqualizerConeOverForgetIter E k⟩)

/-- Typeclass instance registering that `nonSingularObj E` is non-singular. -/
instance instIsNonSingularNonSingularObj [HasNonSingularEqualizers C] (E : Lift C) :
    (nonSingularObj E).IsNonSingular :=
  isNonSingular_nonSingularObj E

/-- Universal morphism `nonSingularObj E ⟶ nonSingularObj F` induced by `φ : E ⟶ F`. -/
noncomputable def nonSingularMap [HasNonSingularEqualizers C] {E F : Lift C} (φ : E ⟶ F) :
    nonSingularObj E ⟶ nonSingularObj F :=
  Fork.IsLimit.lift (isLimitNonSingularEqualizerFork F)
    (nonSingularIncl E ≫ (free C).map φ.f) (by
      have hnat1 : (free C).map φ.f ≫ (free C).map (((naturalIdempotent C).app F).f) =
          (free C).map (((naturalIdempotent C).app E).f) ≫ (free C).map φ.f := by
        apply WeakComonad.Coalgebra.Hom.ext
        simpa [WeakComonad.Coalgebra.comp_f, free_map_f, liftIdemp_def] using
          naturalIdempotent_map_free_eq φ
      have hnat2 : (free C).map φ.f ≫ (naturalIdempotent C).app ((free C).obj F.A) =
          (naturalIdempotent C).app ((free C).obj E.A) ≫ (free C).map φ.f :=
        (naturalIdempotent C).naturality ((free C).map φ.f)
      rw [Category.assoc, hnat1, Category.assoc, hnat2, ← Category.assoc,
        nonSingularIncl_condition, Category.assoc])

/-- Defining compatibility of `nonSingularMap φ` with the equalizer inclusions. -/
@[reassoc (attr := simp)]
theorem nonSingularMap_comp_incl [HasNonSingularEqualizers C] {E F : Lift C} (φ : E ⟶ F) :
    nonSingularMap φ ≫ nonSingularIncl F = nonSingularIncl E ≫ (free C).map φ.f :=
  Fork.IsLimit.lift_ι' (isLimitNonSingularEqualizerFork F) _ _

/-- `nonSingularIncl E` is a monomorphism in `Lift C`. -/
instance instMonoNonSingularIncl [HasNonSingularEqualizers C] (E : Lift C) :
    Mono (nonSingularIncl E) where
  right_cancellation _ _ h :=
    Fork.IsLimit.hom_ext (isLimitNonSingularEqualizerFork E) h

variable (C) in
/-- The equalizer endofunctor `Lift C ⥤ Lift C` sending each lift `E` to `nonSingularObj E`. -/
@[expose]
noncomputable def nonSingularFunctor [HasNonSingularEqualizers C] : Lift C ⥤ Lift C where
  obj := nonSingularObj
  map φ := nonSingularMap φ
  map_id E := by
    rw [← cancel_mono (nonSingularIncl E), nonSingularMap_comp_incl, Category.id_comp]
    change nonSingularIncl E ≫ (free C).map (𝟙 E.A) = nonSingularIncl E
    rw [(free C).map_id, Category.comp_id]
  map_comp {E F G} φ ψ := by
    rw [← cancel_mono (nonSingularIncl G), nonSingularMap_comp_incl, Category.assoc,
      nonSingularMap_comp_incl, nonSingularMap_comp_incl_assoc]
    change nonSingularIncl E ≫ (free C).map (φ.f ≫ ψ.f) =
      nonSingularIncl E ≫ (free C).map φ.f ≫ (free C).map ψ.f
    rw [(free C).map_comp]

/-- Object action of `nonSingularFunctor C`. -/
@[simp]
theorem nonSingularFunctor_obj [HasNonSingularEqualizers C] (E : Lift C) :
    (nonSingularFunctor C).obj E = nonSingularObj E := rfl

/-- Morphism action of `nonSingularFunctor C`. -/
@[simp]
theorem nonSingularFunctor_map [HasNonSingularEqualizers C] {E F : Lift C} (φ : E ⟶ F) :
    (nonSingularFunctor C).map φ = nonSingularMap φ := rfl

/-- Definitional characterization of `Lift.nonSingularFunctor`. -/
theorem nonSingularFunctor_def [HasNonSingularEqualizers C] :
    (nonSingularFunctor C).obj = nonSingularObj ∧
      ∀ {E F : Lift C} (φ : E ⟶ F), (nonSingularFunctor C).map φ = nonSingularMap φ :=
  ⟨rfl, fun _ ↦ rfl⟩

variable (C) in
/-- The canonical natural transformation `η : 𝟭 (Lift C) ⟶ nonSingularFunctor C` induced by
factoring `(lambdaNat C).app E` through `nonSingularEqualizerFork E`. -/
noncomputable def nonSingularUnit [HasNonSingularEqualizers C] :
    𝟭 (Lift C) ⟶ nonSingularFunctor C where
  app E := Fork.IsLimit.lift (isLimitNonSingularEqualizerFork E) ((lambdaNat C).app E)
    (nonSingularLiftFork_eq E)
  naturality {E F} φ := by
    apply (cancel_mono (nonSingularIncl F)).mp
    let uE : E ⟶ nonSingularObj E := Fork.IsLimit.lift (isLimitNonSingularEqualizerFork E)
      ((lambdaNat C).app E) (nonSingularLiftFork_eq E)
    let uF : F ⟶ nonSingularObj F := Fork.IsLimit.lift (isLimitNonSingularEqualizerFork F)
      ((lambdaNat C).app F) (nonSingularLiftFork_eq F)
    have h1 : uF ≫ nonSingularIncl F = (lambdaNat C).app F :=
      Fork.IsLimit.lift_ι' (isLimitNonSingularEqualizerFork F) _ _
    have h2 : uE ≫ nonSingularIncl E = (lambdaNat C).app E :=
      Fork.IsLimit.lift_ι' (isLimitNonSingularEqualizerFork E) _ _
    change (φ ≫ uF) ≫ nonSingularIncl F = (uE ≫ nonSingularMap φ) ≫ nonSingularIncl F
    rw [Category.assoc, h1, Category.assoc, nonSingularMap_comp_incl, ← Category.assoc, h2]
    exact (lambdaNat C).naturality φ

/-- Compatibility of `nonSingularUnit` with `nonSingularIncl` and `lambdaNat`. -/
@[reassoc (attr := simp)]
theorem nonSingularUnit_app_comp_incl [HasNonSingularEqualizers C] (E : Lift C) :
    (nonSingularUnit C).app E ≫ nonSingularIncl E = (lambdaNat C).app E :=
  Fork.IsLimit.lift_ι' (isLimitNonSingularEqualizerFork E) _ _

/-- Underlying morphism identity `(η_E).f ≫ eqToHom _ ≫ ι_E = E.a` for `nonSingularUnit`. -/
@[reassoc]
theorem nonSingularUnit_app_f_comp_ι [HasNonSingularEqualizers C] (E : Lift C) :
    ((nonSingularUnit C).app E).f ≫ eqToHom (nonSingularObj_A E) ≫
      (HasNonSingularEqualizers.equalizerFork E).ι = E.a := by
  have h : ((nonSingularUnit C).app E).f ≫ (nonSingularIncl E).f = E.a :=
    (congrArg WeakComonad.Coalgebra.Hom.f (nonSingularUnit_app_comp_incl E)).trans
      (lambdaNat_app_f E)
  rw [nonSingularIncl_f] at h
  exact h

/-- The component `(nonSingularUnit C).app E` is an isomorphism if and only if `E` is non-singular.
-/
theorem isIso_nonSingularUnit_app_iff [HasNonSingularEqualizers C] (E : Lift C) :
    IsIso ((nonSingularUnit C).app E) ↔ E.IsNonSingular := by
  constructor
  · intro hIso
    exact (isNonSingular_iff_of_iso (asIso ((nonSingularUnit C).app E))).mpr
      (isNonSingular_nonSingularObj E)
  · intro hE
    let invHom : nonSingularObj E ⟶ E :=
      Fork.IsLimit.lift (isLimitNonSingularLiftFork E) (nonSingularIncl E)
        (nonSingularIncl_condition E)
    refine ⟨⟨invHom, ?_, ?_⟩⟩
    · apply Fork.IsLimit.hom_ext (isLimitNonSingularLiftFork E)
      let ηE : E ⟶ nonSingularObj E := (nonSingularUnit C).app E
      change (ηE ≫ invHom) ≫ (lambdaNat C).app E = 𝟙 E ≫ (lambdaNat C).app E
      rw [Category.id_comp, Category.assoc,
        show invHom ≫ (lambdaNat C).app E = nonSingularIncl E from
          Fork.IsLimit.lift_ι' (isLimitNonSingularLiftFork E) _ _]
      exact nonSingularUnit_app_comp_incl E
    · apply Fork.IsLimit.hom_ext (isLimitNonSingularEqualizerFork E)
      let ηE : E ⟶ nonSingularObj E := (nonSingularUnit C).app E
      change (invHom ≫ ηE) ≫ nonSingularIncl E = 𝟙 (nonSingularObj E) ≫ nonSingularIncl E
      rw [Category.id_comp, Category.assoc,
        show ηE ≫ nonSingularIncl E = (lambdaNat C).app E from nonSingularUnit_app_comp_incl E]
      exact Fork.IsLimit.lift_ι' (isLimitNonSingularLiftFork E) _ _

/-- For every lift `E`, `(nonSingularUnit C).app (nonSingularObj E)` is an isomorphism. -/
instance instIsIsoNonSingularUnitAppObj [HasNonSingularEqualizers C] (E : Lift C) :
    IsIso ((nonSingularUnit C).app (nonSingularObj E)) :=
  (isIso_nonSingularUnit_app_iff (nonSingularObj E)).mpr (isNonSingular_nonSingularObj E)

/-- For every lift `E`, `(nonSingularUnit C).app ((nonSingularFunctor C).obj E)` is an isomorphism.
-/
instance instIsIsoNonSingularUnitAppFunctorObj [HasNonSingularEqualizers C] (E : Lift C) :
    IsIso ((nonSingularUnit C).app ((nonSingularFunctor C).obj E)) :=
  instIsIsoNonSingularUnitAppObj E

variable (C) in
/-- The inverse-unit natural isomorphism
`nonSingularFunctor C ⋙ nonSingularFunctor C ⟶ nonSingularFunctor C`, whose component at `E` is
`inv ((nonSingularUnit C).app ((nonSingularFunctor C).obj E))`. -/
@[expose]
noncomputable def nonSingularMult [HasNonSingularEqualizers C] :
    nonSingularFunctor C ⋙ nonSingularFunctor C ⟶ nonSingularFunctor C where
  app E := inv ((nonSingularUnit C).app ((nonSingularFunctor C).obj E))
  naturality {E F} φ := by
    let uE := (nonSingularUnit C).app ((nonSingularFunctor C).obj E)
    let uF := (nonSingularUnit C).app ((nonSingularFunctor C).obj F)
    change (nonSingularFunctor C).map ((nonSingularFunctor C).map φ) ≫ inv uF =
      inv uE ≫ (nonSingularFunctor C).map φ
    apply (cancel_epi uE).mp
    apply (cancel_mono uF).mp
    have h1 : uE ≫ (nonSingularFunctor C).map ((nonSingularFunctor C).map φ) =
        (nonSingularFunctor C).map φ ≫ uF :=
      ((nonSingularUnit C).naturality ((nonSingularFunctor C).map φ)).symm
    calc (uE ≫ (nonSingularFunctor C).map ((nonSingularFunctor C).map φ) ≫ inv uF) ≫ uF
        = (uE ≫ (nonSingularFunctor C).map ((nonSingularFunctor C).map φ)) ≫ (inv uF ≫ uF) := by
            simp only [Category.assoc]
      _ = ((nonSingularFunctor C).map φ ≫ uF) ≫ 𝟙 _ := by rw [h1, IsIso.inv_hom_id]
      _ = (uE ≫ inv uE) ≫ (nonSingularFunctor C).map φ ≫ uF := by
            rw [IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
      _ = (uE ≫ inv uE ≫ (nonSingularFunctor C).map φ) ≫ uF := by simp only [Category.assoc]

/-- Component formula for `nonSingularMult`. -/
@[simp]
theorem nonSingularMult_app [HasNonSingularEqualizers C] (E : Lift C) :
    (nonSingularMult C).app E =
      inv ((nonSingularUnit C).app ((nonSingularFunctor C).obj E)) := rfl

/-- `nonSingularMult C` is a natural isomorphism. -/
instance instIsIsoNonSingularMult [HasNonSingularEqualizers C] :
    IsIso (nonSingularMult C) := by
  have : ∀ X : Lift C, IsIso ((nonSingularMult C).app X) := fun X ↦ by
    rw [nonSingularMult_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app (nonSingularMult C)

/-- Left unit law for `(nonSingularFunctor C, nonSingularUnit C, nonSingularMult C)`. -/
@[reassoc]
theorem nonSingularMult_left_unit [HasNonSingularEqualizers C] (E : Lift C) :
    (nonSingularUnit C).app ((nonSingularFunctor C).obj E) ≫ (nonSingularMult C).app E =
      𝟙 ((nonSingularFunctor C).obj E) :=
  IsIso.hom_inv_id ((nonSingularUnit C).app ((nonSingularFunctor C).obj E))

/-- Associativity law for `(nonSingularFunctor C, nonSingularUnit C, nonSingularMult C)`. -/
@[reassoc]
theorem nonSingularMult_assoc [HasNonSingularEqualizers C] (E : Lift C) :
    (nonSingularFunctor C).map ((nonSingularMult C).app E) ≫ (nonSingularMult C).app E =
      (nonSingularMult C).app ((nonSingularFunctor C).obj E) ≫ (nonSingularMult C).app E := by
  let FE := (nonSingularFunctor C).obj E
  let FFE := (nonSingularFunctor C).obj FE
  have h1 : (nonSingularFunctor C).map ((nonSingularMult C).app E) =
      (nonSingularMult C).app FE := by
    let u2 := (nonSingularUnit C).app FFE
    apply (cancel_epi u2).mp
    have hnat : u2 ≫ (nonSingularFunctor C).map ((nonSingularMult C).app E) =
        (nonSingularMult C).app E ≫ (nonSingularUnit C).app FE :=
      ((nonSingularUnit C).naturality ((nonSingularMult C).app E)).symm
    have hlhs : u2 ≫ (nonSingularFunctor C).map ((nonSingularMult C).app E) = 𝟙 FFE :=
      hnat.trans (IsIso.inv_hom_id ((nonSingularUnit C).app FE))
    have hrhs : u2 ≫ (nonSingularMult C).app FE = 𝟙 FFE :=
      IsIso.hom_inv_id u2
    exact hlhs.trans hrhs.symm
  exact congrArg (· ≫ (nonSingularMult C).app E) h1

/-- On any non-singular lift `E`, the two unit whiskerings agree:
`nonSingularFunctor.map (η_E) = η_{nonSingularObj E}`. -/
theorem nonSingularFunctor_map_unit_of_isNonSingular [HasNonSingularEqualizers C] (E : Lift C)
    [E.IsNonSingular] :
    (nonSingularFunctor C).map ((nonSingularUnit C).app E) =
      (nonSingularUnit C).app ((nonSingularFunctor C).obj E) := by
  have : IsIso ((nonSingularUnit C).app E) := (isIso_nonSingularUnit_app_iff E).mpr inferInstance
  have hnat := (nonSingularUnit C).naturality ((nonSingularUnit C).app E)
  dsimp at hnat
  exact (cancel_epi ((nonSingularUnit C).app E)).mp hnat.symm

/-- The right unit law `(nonSingularFunctor C).map (η_E) ≫ μ_E = 𝟙` holds at a lift `E` if and
only if `(nonSingularFunctor C).map (η_E) = η_{nonSingularObj E}`. -/
theorem nonSingularMult_right_unit_iff [HasNonSingularEqualizers C] (E : Lift C) :
    (nonSingularFunctor C).map ((nonSingularUnit C).app E) ≫ (nonSingularMult C).app E =
        𝟙 ((nonSingularFunctor C).obj E) ↔
      (nonSingularFunctor C).map ((nonSingularUnit C).app E) =
        (nonSingularUnit C).app ((nonSingularFunctor C).obj E) := by
  rw [nonSingularMult_app, IsIso.comp_inv_eq]
  exact ⟨fun h ↦ h.trans (Category.id_comp _), fun h ↦ h.trans (Category.id_comp _).symm⟩

/-- Left-exactness of `nonSingularFunctor C` for any shape `J`: if `C` has limits of shape `J`
preserved by every iterate `iter T k`, then `nonSingularFunctor C` preserves limits of shape `J`.
-/
theorem preservesLimitsOfShape_nonSingularFunctor [HasNonSingularEqualizers C]
    (J : Type w) [Category.{w'} J] [HasLimitsOfShape J C]
    [∀ k : ℕ, PreservesLimitsOfShape J (iter (T (C := C)) k)] :
    PreservesLimitsOfShape J (nonSingularFunctor C) where
  preservesLimit {K} := by
    let c₀ : Cone (K ⋙ forget C) := limit.cone (K ⋙ forget C)
    have hc₀ : IsLimit c₀ := limit.isLimit (K ⋙ forget C)
    have hlimK : ∀ k : ℕ, IsLimit ((iter T k).mapCone c₀) := fun k ↦
      isLimitOfPreserves (iter T k) hc₀
    let lK : Cone K := liftCone K c₀ (isLimitIterOneEquiv c₀ (hlimK 1))
      (isLimitIterOneEquiv _ (isLimitIterSuccEquiv c₀ 1 (hlimK 2)))
    have hlK : IsLimit lK := isLimitOfPreservesT hc₀ (isLimitIterOneEquiv c₀ (hlimK 1))
      (isLimitIterOneEquiv _ (isLimitIterSuccEquiv c₀ 1 (hlimK 2)))
    refine preservesLimit_of_preserves_limit_cone hlK ?_
    let cF : Cone ((K ⋙ nonSingularFunctor C) ⋙ forget C) :=
      (forget C).mapCone ((nonSingularFunctor C).mapCone lK)
    have hTpres : ∀ k : ℕ, IsLimit ((iter T k).mapCone cF) := fun k ↦ by
      have hlimTk : IsLimit ((iter T k).mapCone (T.mapCone c₀)) :=
        isLimitIterSuccEquiv c₀ k (hlimK (k + 1))
      have hfork := isLimitEqualizerForkIter lK.pt k
      have hnatMap : ∀ {E F : Lift C} (φ : E ⟶ F),
          (nonSingularMap φ).f ≫ (nonSingularIncl F).f =
            (nonSingularIncl E).f ≫ T.map φ.f := fun φ ↦
        congrArg WeakComonad.Coalgebra.Hom.f (nonSingularMap_comp_incl φ)
      let mkTCone (s : Cone (((K ⋙ nonSingularFunctor C) ⋙ forget C) ⋙ iter T k)) :
          Cone ((K ⋙ forget C) ⋙ T ⋙ iter T k) :=
        { pt := s.pt
          π :=
            { app := fun j ↦ s.π.app j ≫ (iter T k).map (nonSingularIncl (K.obj j)).f
              naturality := fun {j j'} f ↦ by
                have hnatk : (iter T k).map (nonSingularMap (K.map f)).f ≫
                    (iter T k).map (nonSingularIncl (K.obj j')).f =
                  (iter T k).map (nonSingularIncl (K.obj j)).f ≫
                    (iter T k).map (T.map (K.map f).f) :=
                  ((iter T k).map_comp _ _).symm.trans
                    ((congrArg (iter T k).map (hnatMap (K.map f))).trans
                      ((iter T k).map_comp _ _))
                have hw := s.w f
                dsimp at hw ⊢
                rw [Category.id_comp, ← hw]
                change (s.π.app j ≫ (iter T k).map (nonSingularMap (K.map f)).f) ≫
                    (iter T k).map (nonSingularIncl (K.obj j')).f =
                  (s.π.app j ≫ (iter T k).map (nonSingularIncl (K.obj j)).f) ≫
                    (iter T k).map (T.map (K.map f).f)
                rw [Category.assoc, Category.assoc]
                exact congrArg (s.π.app j ≫ ·) hnatk } }
      have hu_eq : ∀ s : Cone (((K ⋙ nonSingularFunctor C) ⋙ forget C) ⋙ iter T k),
          hlimTk.lift (mkTCone s) ≫ (iter T k).map (liftIdemp lK.pt) =
          hlimTk.lift (mkTCone s) ≫ (iter T k).map (freeIdemp lK.pt) := fun s ↦ by
        apply hlimTk.hom_ext
        intro j
        let πj : lK.pt ⟶ K.obj j := lK.π.app j
        let u : s.pt ⟶ (iter T k).obj (T.obj lK.pt.A) := hlimTk.lift (mkTCone s)
        have hu_fac : u ≫ (iter T k).map (T.map πj.f) =
            s.π.app j ≫ (iter T k).map (nonSingularIncl (K.obj j)).f :=
          hlimTk.fac (mkTCone s) j
        have hcond : (nonSingularIncl (K.obj j)).f ≫ liftIdemp (K.obj j) =
            (nonSingularIncl (K.obj j)).f ≫ freeIdemp (K.obj j) := by
          rw [nonSingularIncl_f]
          change (eqToHom (nonSingularObj_A (K.obj j)) ≫
              (HasNonSingularEqualizers.equalizerFork (K.obj j)).ι) ≫ liftIdemp (K.obj j) =
            (eqToHom (nonSingularObj_A (K.obj j)) ≫
              (HasNonSingularEqualizers.equalizerFork (K.obj j)).ι) ≫ freeIdemp (K.obj j)
          rw [Category.assoc, Category.assoc]
          exact congrArg (eqToHom _ ≫ ·)
            (HasNonSingularEqualizers.equalizerFork (K.obj j)).condition
        have hcondk : (iter T k).map (nonSingularIncl (K.obj j)).f ≫
            (iter T k).map (liftIdemp (K.obj j)) =
            (iter T k).map (nonSingularIncl (K.obj j)).f ≫
              (iter T k).map (freeIdemp (K.obj j)) :=
          ((iter T k).map_comp _ _).symm.trans
            ((congrArg (iter T k).map hcond).trans ((iter T k).map_comp _ _))
        change (u ≫ (iter T k).map (liftIdemp lK.pt)) ≫ (iter T k).map (T.map πj.f) =
          (u ≫ (iter T k).map (freeIdemp lK.pt)) ≫ (iter T k).map (T.map πj.f)
        rw [Category.assoc, ← (iter T k).map_comp, ← naturalIdempotent_map_free_eq πj,
          (iter T k).map_comp, ← Category.assoc, hu_fac, Category.assoc, ← (iter T k).map_comp,
          ← freeIdemp_naturality πj, (iter T k).map_comp, ← Category.assoc, hu_fac]
        change (s.π.app j ≫ (iter T k).map (nonSingularIncl (K.obj j)).f) ≫
            (iter T k).map (liftIdemp (K.obj j)) =
          (s.π.app j ≫ (iter T k).map (nonSingularIncl (K.obj j)).f) ≫
            (iter T k).map (freeIdemp (K.obj j))
        rw [Category.assoc, Category.assoc]
        exact congrArg (s.π.app j ≫ ·) hcondk
      have hcomm : ∀ j : J,
          (iter T k).map (nonSingularMap (lK.π.app j)).f ≫
            (iter T k).map ((nonSingularIncl (K.obj j)).f :
              (nonSingularObj (K.obj j)).A ⟶ T.obj (K.obj j).A) =
          (iter T k).map ((nonSingularIncl lK.pt).f :
            (nonSingularObj lK.pt).A ⟶ T.obj lK.pt.A) ≫
            (iter T k).map (T.map (lK.π.app j).f) := fun j ↦
        ((iter T k).map_comp _ _).symm.trans
          ((congrArg (iter T k).map (hnatMap (lK.π.app j))).trans ((iter T k).map_comp _ _))
      have hinclEq : (iter T k).map (eqToHom (nonSingularObj_A lK.pt)) ≫
          (iter T k).map (HasNonSingularEqualizers.equalizerFork lK.pt).ι =
          (iter T k).map ((nonSingularIncl lK.pt).f :
            (nonSingularObj lK.pt).A ⟶ T.obj lK.pt.A) :=
        ((iter T k).map_comp _ _).symm.trans
          (congrArg (iter T k).map (nonSingularIncl_f lK.pt).symm)
      have hinclEqSymm : (iter T k).map (eqToHom (nonSingularObj_A lK.pt).symm) ≫
          (iter T k).map ((nonSingularIncl lK.pt).f :
            (nonSingularObj lK.pt).A ⟶ T.obj lK.pt.A) =
          (iter T k).map (HasNonSingularEqualizers.equalizerFork lK.pt).ι := by
        have h1 : (iter T k).map (eqToHom (nonSingularObj_A lK.pt).symm) ≫
            ((iter T k).map (eqToHom (nonSingularObj_A lK.pt)) ≫
              (iter T k).map (HasNonSingularEqualizers.equalizerFork lK.pt).ι) =
            (iter T k).map (HasNonSingularEqualizers.equalizerFork lK.pt).ι := by
          rw [← Category.assoc, ← (iter T k).map_comp, eqToHom_trans, eqToHom_refl,
            (iter T k).map_id, Category.id_comp]
        exact (congrArg ((iter T k).map (eqToHom (nonSingularObj_A lK.pt).symm) ≫ ·)
          hinclEq.symm).trans h1
      refine
        { lift := fun s ↦ Fork.IsLimit.lift hfork (hlimTk.lift (mkTCone s)) (hu_eq s) ≫
            (iter T k).map (eqToHom (nonSingularObj_A lK.pt).symm)
          fac := fun s j ↦ ?_
          uniq := fun s m hm ↦ ?_ }
      · have hforkj := isLimitEqualizerForkIter (K.obj j) k
        have hmonoForkj :
            Mono ((iter T k).map (HasNonSingularEqualizers.equalizerFork (K.obj j)).ι) :=
          ⟨fun _ _ h ↦ Fork.IsLimit.hom_ext hforkj h⟩
        have hmonoInclj : Mono ((iter T k).map (nonSingularIncl (K.obj j)).f) := by
          have heq : (iter T k).map ((nonSingularIncl (K.obj j)).f :
                (nonSingularObj (K.obj j)).A ⟶ T.obj (K.obj j).A) =
              (iter T k).map (eqToHom (nonSingularObj_A (K.obj j))) ≫
                (iter T k).map (HasNonSingularEqualizers.equalizerFork (K.obj j)).ι :=
            (congrArg (iter T k).map (nonSingularIncl_f (K.obj j))).trans
              ((iter T k).map_comp _ _)
          exact ⟨fun g₁ g₂ h ↦ by
            have h' : (g₁ ≫ (iter T k).map (eqToHom (nonSingularObj_A (K.obj j)))) ≫
                (iter T k).map (HasNonSingularEqualizers.equalizerFork (K.obj j)).ι =
                (g₂ ≫ (iter T k).map (eqToHom (nonSingularObj_A (K.obj j)))) ≫
                (iter T k).map (HasNonSingularEqualizers.equalizerFork (K.obj j)).ι := by
              rw [Category.assoc, Category.assoc, ← heq]
              exact h
            exact (cancel_mono ((iter T k).map (eqToHom (nonSingularObj_A (K.obj j))))).mp
              (hmonoForkj.right_cancellation _ _ h')⟩
        refine (@cancel_mono _ _ _ _ _ _ hmonoInclj _ _).mp ?_
        let w := Fork.IsLimit.lift hfork (hlimTk.lift (mkTCone s)) (hu_eq s)
        have hstep1 :
            (iter T k).map (eqToHom (nonSingularObj_A lK.pt).symm) ≫
              (iter T k).map (nonSingularMap (lK.π.app j)).f ≫
              (iter T k).map ((nonSingularIncl (K.obj j)).f :
                (nonSingularObj (K.obj j)).A ⟶ T.obj (K.obj j).A) =
            (iter T k).map (HasNonSingularEqualizers.equalizerFork lK.pt).ι ≫
              (iter T k).map (T.map (lK.π.app j).f) :=
          (congrArg ((iter T k).map (eqToHom (nonSingularObj_A lK.pt).symm) ≫ ·) (hcomm j)).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ (iter T k).map (T.map (lK.π.app j).f)) hinclEqSymm))
        have hgoal :
            (w ≫ (iter T k).map (eqToHom (nonSingularObj_A lK.pt).symm)) ≫
              (iter T k).map (nonSingularMap (lK.π.app j)).f ≫
              (iter T k).map ((nonSingularIncl (K.obj j)).f :
                (nonSingularObj (K.obj j)).A ⟶ T.obj (K.obj j).A) =
            s.π.app j ≫ (iter T k).map ((nonSingularIncl (K.obj j)).f :
                (nonSingularObj (K.obj j)).A ⟶ T.obj (K.obj j).A) := by
          have hwι : w ≫ (iter T k).map (HasNonSingularEqualizers.equalizerFork lK.pt).ι =
              hlimTk.lift (mkTCone s) := Fork.IsLimit.lift_ι' hfork _ _
          exact (Category.assoc _ _ _).trans <|
            (congrArg (w ≫ ·) hstep1).trans <|
            (Category.assoc _ _ _).symm.trans <|
            (congrArg (· ≫ (iter T k).map (T.map (lK.π.app j).f)) hwι).trans
              (hlimTk.fac (mkTCone s) j)
        simpa [cF, Category.assoc] using hgoal
      · let m' : s.pt ⟶ (iter T k).obj (nonSingularObj lK.pt).A := m
        change m' = _
        apply (cancel_mono ((iter T k).map (eqToHom (nonSingularObj_A lK.pt)))).mp
        have hcancel : ∀ {X : C}
            (g : X ⟶ (iter T k).obj (HasNonSingularEqualizers.equalizerFork lK.pt).pt),
            (g ≫ (iter T k).map (eqToHom (nonSingularObj_A lK.pt).symm)) ≫
              (iter T k).map (eqToHom (nonSingularObj_A lK.pt)) = g := fun g ↦ by
          rw [Category.assoc, ← (iter T k).map_comp, eqToHom_trans, eqToHom_refl,
            (iter T k).map_id, Category.comp_id]
        refine Eq.trans ?_ (hcancel _).symm
        apply Fork.IsLimit.hom_ext hfork
        refine Eq.trans ?_ (Fork.IsLimit.lift_ι' hfork (hlimTk.lift (mkTCone s)) (hu_eq s)).symm
        apply hlimTk.hom_ext
        intro j
        refine Eq.trans ?_ (hlimTk.fac (mkTCone s) j).symm
        have hstep :
            (iter T k).map (eqToHom (nonSingularObj_A lK.pt)) ≫
              (iter T k).map (HasNonSingularEqualizers.equalizerFork lK.pt).ι ≫
              (iter T k).map (T.map (lK.π.app j).f) =
            (iter T k).map (nonSingularMap (lK.π.app j)).f ≫
              (iter T k).map ((nonSingularIncl (K.obj j)).f :
                (nonSingularObj (K.obj j)).A ⟶ T.obj (K.obj j).A) :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (iter T k).map (T.map (lK.π.app j).f)) hinclEq).trans (hcomm j).symm)
        have hmj : m' ≫ (iter T k).map (nonSingularMap (lK.π.app j)).f = s.π.app j := hm j
        exact (Category.assoc _ _ _).trans <|
          (Category.assoc _ _ _).trans <|
          (congrArg (m' ≫ ·) hstep).trans <|
          (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ (iter T k).map ((nonSingularIncl (K.obj j)).f :
              (nonSingularObj (K.obj j)).A ⟶ T.obj (K.obj j).A)) hmj)
    exact isLimitOfForgetIsLimit ((nonSingularFunctor C).mapCone lK)
      (isLimitIterZeroEquiv cF (hTpres 0)) (isLimitIterOneEquiv cF (hTpres 1))

/-- If `C` has all finite limits and every iterate `iter T k` preserves finite limits, then
`nonSingularFunctor C` preserves all finite limits. -/
theorem preservesFiniteLimits_nonSingularFunctor [HasNonSingularEqualizers C]
    [HasFiniteLimits C] [∀ k : ℕ, PreservesFiniteLimits (iter (T (C := C)) k)] :
    PreservesFiniteLimits (nonSingularFunctor C) where
  preservesFiniteLimits J _ _ :=
    preservesLimitsOfShape_nonSingularFunctor J

end EqualizerFunctor

section AddCommGrpWitnesses

open MonoidalCategory

/-- File-local diagonal tangent category instance on `AddCommGrpCat.{u}`. -/
noncomputable local instance instTangentCategoryAddCommGrpWitness :
    TangentCategory AddCommGrpCat.{u} :=
  addCommGrpCatTangent.{u}

/-- File-local Cartesian monoidal category instance on `AddCommGrpCat.{u}`. -/
noncomputable local instance instCartesianMonoidalAddCommGrpWitness :
    CartesianMonoidalCategory AddCommGrpCat.{u} :=
  AddCommGrpCat.cartesianMonoidalCategory.{u}

private abbrev intGrp : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (ULift.{u} ℤ)

private lemma intGrp_id_ne_zero : (𝟙 intGrp.{u} : intGrp.{u} ⟶ intGrp.{u}) ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg (fun f : intGrp.{u} ⟶ intGrp.{u} ↦
    ULift.down (f (ULift.up (1 : ℤ)))) h)

private lemma addCommGrpCatTangent_T_map_zero {X Y : AddCommGrpCat.{u}} :
    (T (C := AddCommGrpCat.{u})).map (0 : X ⟶ Y) = 0 := by
  change (diagEndofunctor AddCommGrpCat.{u}).map (0 : X ⟶ Y) = 0
  apply CartesianMonoidalCategory.hom_ext
  · change CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst X X ≫ (0 : X ⟶ Y))
        (CartesianMonoidalCategory.snd X X ≫ (0 : X ⟶ Y)) ≫
        CartesianMonoidalCategory.fst Y Y = (0 : X ⊗ X ⟶ Y ⊗ Y) ≫ CartesianMonoidalCategory.fst Y Y
    rw [CartesianMonoidalCategory.lift_fst, Limits.comp_zero, Limits.zero_comp]
  · change CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst X X ≫ (0 : X ⟶ Y))
        (CartesianMonoidalCategory.snd X X ≫ (0 : X ⟶ Y)) ≫
        CartesianMonoidalCategory.snd Y Y = (0 : X ⊗ X ⟶ Y ⊗ Y) ≫ CartesianMonoidalCategory.snd Y Y
    rw [CartesianMonoidalCategory.lift_snd, Limits.comp_zero, Limits.zero_comp]

/-- The free lift on `ULift.{u} ℤ` in `AddCommGrpCat.{u}` with tangent structure
`addCommGrpCatTangent.{u}`. -/
@[expose]
noncomputable def freeLiftInt : Lift AddCommGrpCat.{u} :=
  (free AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))

/-- Definitional characterization of `Lift.freeLiftInt`. -/
theorem freeLiftInt_def :
    freeLiftInt.{u} = (free AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ)) := rfl

/-- The free lift on `ULift.{u} ℤ` is non-singular. -/
theorem isNonSingular_freeLiftInt : freeLiftInt.{u}.IsNonSingular :=
  isNonSingular_free intGrp.{u}

/-- The trivial lift on `ULift.{u} ℤ` is non-singular. -/
theorem isNonSingular_trivialLiftInt :
    (trivial (AddCommGrpCat.of (ULift.{u} ℤ))).IsNonSingular :=
  isNonSingular_trivial intGrp.{u}

/-- The free lift `freeLiftInt` is genuinely distinct from the trivial lift on `T (ULift.{u} ℤ)`.
-/
theorem freeLiftInt_a_ne_zero : freeLiftInt.{u}.a ≠ zero.app freeLiftInt.{u}.A := by
  intro h
  let G := intGrp.{u}
  have heq :
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst G G) (0 : G ⊗ G ⟶ G))
        (CartesianMonoidalCategory.lift (0 : G ⊗ G ⟶ G) (CartesianMonoidalCategory.snd G G)) =
      CartesianMonoidalCategory.lift (𝟙 (G ⊗ G)) (0 : G ⊗ G ⟶ G ⊗ G) := by
    change ((free AddCommGrpCat.{u}).obj G).a = zero.app (T.obj G) at h
    rw [free_obj_a, TangentCategory.ofPreadditiveCartesian_ℓ_app,
      TangentCategory.ofPreadditiveCartesian_zero_app] at h
    simp only [TangentCategory.ofPreadditiveCartesian_T, diagEndofunctor_obj] at h
    exact h
  have hsnd := congrArg (· ≫ CartesianMonoidalCategory.snd (G ⊗ G) (G ⊗ G)) heq
  rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd] at hsnd
  have hsnd2 := congrArg (· ≫ CartesianMonoidalCategory.snd G G) hsnd
  rw [CartesianMonoidalCategory.lift_snd, Limits.zero_comp] at hsnd2
  have hcomp := congrArg (CartesianMonoidalCategory.lift (0 : G ⟶ G) (𝟙 G) ≫ ·) hsnd2
  rw [CartesianMonoidalCategory.lift_snd, Limits.comp_zero] at hcomp
  exact intGrp_id_ne_zero hcomp

/-- The zero lift `(ULift.{u} ℤ, 0)` in `AddCommGrpCat.{u}`: a genuine lift whose structure
morphism is the zero homomorphism. -/
@[expose]
noncomputable def zeroLiftInt : Lift AddCommGrpCat.{u} where
  A := AddCommGrpCat.of (ULift.{u} ℤ)
  a := (0 : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ T.obj (AddCommGrpCat.of (ULift.{u} ℤ)))
  coassoc := by
    change (0 : intGrp.{u} ⟶ T.obj intGrp.{u}) ≫ ℓ.app intGrp.{u} =
      0 ≫ T.map (0 : intGrp.{u} ⟶ T.obj intGrp.{u})
    rw [Limits.zero_comp, Limits.zero_comp]

/-- Definitional characterization of `Lift.zeroLiftInt`. -/
theorem zeroLiftInt_def :
    zeroLiftInt.{u}.A = AddCommGrpCat.of (ULift.{u} ℤ) ∧
      zeroLiftInt.{u}.a = (0 : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
        T.obj (AddCommGrpCat.of (ULift.{u} ℤ))) :=
  ⟨rfl, rfl⟩

/-- The underlying object of `zeroLiftInt` is `AddCommGrpCat.of (ULift.{u} ℤ)`. -/
@[simp]
theorem zeroLiftInt_A : zeroLiftInt.{u}.A = AddCommGrpCat.of (ULift.{u} ℤ) := rfl

/-- The structure morphism of `zeroLiftInt` is the zero homomorphism. -/
@[simp]
theorem zeroLiftInt_a :
    zeroLiftInt.{u}.a = (0 : AddCommGrpCat.of (ULift.{u} ℤ) ⟶
      T.obj (AddCommGrpCat.of (ULift.{u} ℤ))) := rfl

/-- `zeroLiftInt` is a singular (not non-singular) lift in `AddCommGrpCat.{u}`. -/
theorem not_isNonSingular_zeroLiftInt : ¬ zeroLiftInt.{u}.IsNonSingular := by
  intro hns
  have : Mono zeroLiftInt.{u}.a := isMono_lift_of_isNonSingular zeroLiftInt.{u}
  have h0 : (𝟙 intGrp.{u} : intGrp.{u} ⟶ intGrp.{u}) ≫ zeroLiftInt.{u}.a =
      (0 : intGrp.{u} ⟶ intGrp.{u}) ≫ zeroLiftInt.{u}.a := by
    change (𝟙 intGrp.{u} : intGrp.{u} ⟶ intGrp.{u}) ≫ (0 : intGrp.{u} ⟶ T.obj intGrp.{u}) =
      (0 : intGrp.{u} ⟶ intGrp.{u}) ≫ (0 : intGrp.{u} ⟶ T.obj intGrp.{u})
    rw [Limits.comp_zero, Limits.zero_comp]
  exact intGrp_id_ne_zero ((cancel_mono zeroLiftInt.{u}.a).mp h0)

/-- `AddCommGrpCat.{u}` with `addCommGrpCatTangent.{u}` satisfies `HasNonSingularEqualizers`. -/
@[expose, instance_reducible]
noncomputable def hasNonSingularEqualizersAddCommGrpCat :
    HasNonSingularEqualizers AddCommGrpCat.{u} :=
  let : ∀ k : ℕ, PreservesLimitsOfShape WalkingParallelPair
      (iter (T (C := AddCommGrpCat.{u})) k) := fun k ↦ by
    have hpresT : PreservesLimitsOfShape WalkingParallelPair (T (C := AddCommGrpCat.{u})) := by
      change PreservesLimitsOfShape WalkingParallelPair (diagEndofunctor AddCommGrpCat.{u})
      exact (instPreservesLimitsOfSizeDiagEndofunctor AddCommGrpCat.{u}).preservesLimitsOfShape
    induction k with
    | zero =>
      change PreservesLimitsOfShape WalkingParallelPair (𝟭 AddCommGrpCat.{u})
      exact id_preservesLimitsOfSize.preservesLimitsOfShape
    | succ k _ =>
      change PreservesLimitsOfShape WalkingParallelPair (iter (T (C := AddCommGrpCat.{u})) k ⋙ T)
      exact comp_preservesLimitsOfShape (iter (T (C := AddCommGrpCat.{u})) k) T
  hasNonSingularEqualizersOfHasEqualizers AddCommGrpCat.{u}

/-- On `AddCommGrpCat.{u}`, the equalizer of `(liftIdemp zeroLiftInt, freeIdemp zeroLiftInt)` is
isomorphic to `ULift.{u} ℤ` (via the second factor `v ↦ (0, v)` of `T(ℤ) = ℤ × ℤ`). -/
theorem nonempty_iso_nonSingularObj_zeroLiftInt :
    let := hasNonSingularEqualizersAddCommGrpCat.{u}
    Nonempty ((nonSingularObj zeroLiftInt.{u}).A ≅ AddCommGrpCat.of (ULift.{u} ℤ)) := by
  intro _
  let G := intGrp.{u}
  have hlift : liftIdemp zeroLiftInt.{u} = (0 : G ⊗ G ⟶ G ⊗ G) := by
    change T.map (0 : G ⟶ T.obj G) ≫ T.map (p.app G) = 0
    rw [addCommGrpCatTangent_T_map_zero, Limits.zero_comp]
  have hfree : freeIdemp zeroLiftInt.{u} =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst G G) (0 : G ⊗ G ⟶ G) := by
    change p.app G ≫ zero.app G = _
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [TangentCategory.ofPreadditiveCartesian_p_app,
        TangentCategory.ofPreadditiveCartesian_zero_app]
  let ι₂ : G ⟶ G ⊗ G := CartesianMonoidalCategory.lift (0 : G ⟶ G) (𝟙 G)
  have hι₂_eq : (ι₂ : G ⟶ T.obj zeroLiftInt.{u}.A) ≫ liftIdemp zeroLiftInt.{u} =
      (ι₂ : G ⟶ T.obj zeroLiftInt.{u}.A) ≫ freeIdemp zeroLiftInt.{u} := by
    have hL : (ι₂ : G ⟶ T.obj zeroLiftInt.{u}.A) ≫ liftIdemp zeroLiftInt.{u} =
        (0 : G ⟶ G ⊗ G) := (congrArg (ι₂ ≫ ·) hlift).trans Limits.comp_zero
    have hR : (ι₂ : G ⟶ T.obj zeroLiftInt.{u}.A) ≫ freeIdemp zeroLiftInt.{u} =
        (0 : G ⟶ G ⊗ G) := by
      refine (congrArg (ι₂ ≫ ·) hfree).trans ?_
      change ι₂ ≫ CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst G G)
          (0 : G ⊗ G ⟶ G) = (0 : G ⟶ G ⊗ G)
      apply CartesianMonoidalCategory.hom_ext
      · rw [Limits.zero_comp, Category.assoc, CartesianMonoidalCategory.lift_fst]
        exact CartesianMonoidalCategory.lift_fst (0 : G ⟶ G) (𝟙 G)
      · rw [Limits.zero_comp, Category.assoc, CartesianMonoidalCategory.lift_snd]
        exact Limits.comp_zero
    exact hL.trans hR.symm
  have hforkLim : IsLimit (Fork.ofι (ι₂ : G ⟶ T.obj zeroLiftInt.{u}.A) hι₂_eq) := by
    refine Fork.IsLimit.mk _ (fun s ↦
        (s.ι : s.pt ⟶ G ⊗ G) ≫ CartesianMonoidalCategory.snd G G) ?_ ?_
    · intro s
      have hcond : (s.ι : s.pt ⟶ G ⊗ G) ≫
          CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst G G) (0 : G ⊗ G ⟶ G) =
          0 := by
        have h1 : (s.ι : s.pt ⟶ G ⊗ G) ≫
            CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst G G) 0 =
            s.ι ≫ freeIdemp zeroLiftInt.{u} := congrArg (s.ι ≫ ·) hfree.symm
        have h2 : s.ι ≫ liftIdemp zeroLiftInt.{u} = 0 :=
          (congrArg (s.ι ≫ ·) hlift).trans Limits.comp_zero
        exact h1.trans (s.condition.symm.trans h2)
      have hfst : (s.ι : s.pt ⟶ G ⊗ G) ≫ CartesianMonoidalCategory.fst G G = 0 := by
        have h := congrArg (· ≫ CartesianMonoidalCategory.fst G G) hcond
        simpa [Category.assoc] using h
      change ((s.ι : s.pt ⟶ G ⊗ G) ≫ CartesianMonoidalCategory.snd G G) ≫
          CartesianMonoidalCategory.lift (0 : G ⟶ G) (𝟙 G) = s.ι
      apply CartesianMonoidalCategory.hom_ext
      · simpa [Category.assoc] using hfst.symm
      · simp
    · intro s m hm
      have h : (m ≫ ι₂) ≫ CartesianMonoidalCategory.snd G G =
          (s.ι : s.pt ⟶ G ⊗ G) ≫ CartesianMonoidalCategory.snd G G :=
        congrArg (· ≫ CartesianMonoidalCategory.snd G G) hm
      rw [Category.assoc] at h
      have h2 : ι₂ ≫ CartesianMonoidalCategory.snd G G = 𝟙 G :=
        CartesianMonoidalCategory.lift_snd (0 : G ⟶ G) (𝟙 G)
      rw [h2] at h
      exact (Category.comp_id m).symm.trans h
  exact ⟨IsLimit.conePointUniqueUpToIso (isLimitNonSingularForkBase zeroLiftInt.{u}) hforkLim⟩

/-- In `AddCommGrpCat.{u}`, `(nonSingularObj zeroLiftInt).A` is nontrivial (has a nonzero
endomorphism `𝟙 ≠ 0`). -/
theorem id_ne_zero_nonSingularObj_zeroLiftInt :
    let := hasNonSingularEqualizersAddCommGrpCat.{u}
    (𝟙 (nonSingularObj zeroLiftInt.{u}).A) ≠ 0 := by
  intro _
  obtain ⟨e⟩ := nonempty_iso_nonSingularObj_zeroLiftInt.{u}
  intro h
  exact intGrp_id_ne_zero (by
    calc 𝟙 intGrp.{u} = e.inv ≫ 𝟙 _ ≫ e.hom := by simp
      _ = e.inv ≫ 0 ≫ e.hom := by rw [h]
      _ = 0 := by simp)

/-- Any morphism from `zeroLiftInt` into a non-singular lift in `AddCommGrpCat.{u}` has zero
underlying morphism. -/
theorem hom_f_eq_zero_of_zeroLiftInt {E : Lift AddCommGrpCat.{u}}
    (hE : E.IsNonSingular) (φ : zeroLiftInt.{u} ⟶ E) : φ.f = 0 := by
  have : Mono E.a := isMono_lift_of_isNonSingular E
  have h : φ.f ≫ E.a = (0 : intGrp.{u} ⟶ E.A) ≫ E.a := by
    rw [← hom_h φ]
    change (0 : intGrp.{u} ⟶ T.obj intGrp.{u}) ≫ T.map φ.f = (0 : intGrp.{u} ⟶ E.A) ≫ E.a
    rw [Limits.zero_comp, Limits.zero_comp]
  exact (cancel_mono E.a).mp h

private lemma nonSingularMap_f_eq_zero_of_f_eq_zero
    {E F : Lift AddCommGrpCat.{u}} (φ : E ⟶ F) (hφ : φ.f = 0) :
    let := hasNonSingularEqualizersAddCommGrpCat.{u}
    (nonSingularMap φ).f = 0 := by
  intro _
  have hmonoFork : Mono (HasNonSingularEqualizers.equalizerFork F).ι :=
    ⟨fun _ _ h ↦ Fork.IsLimit.hom_ext (isLimitNonSingularForkBase F) h⟩
  have hmonoIncl : Mono (nonSingularIncl F).f :=
    ⟨fun g₁ g₂ h ↦ by
      have h' : (g₁ ≫ eqToHom (nonSingularObj_A F)) ≫
          (HasNonSingularEqualizers.equalizerFork F).ι =
          (g₂ ≫ eqToHom (nonSingularObj_A F)) ≫
          (HasNonSingularEqualizers.equalizerFork F).ι := by
        rw [Category.assoc, Category.assoc, ← nonSingularIncl_f F]
        exact h
      exact (cancel_mono (eqToHom (nonSingularObj_A F))).mp
        (hmonoFork.right_cancellation _ _ h')⟩
  apply (@cancel_mono _ _ _ _ _ _ hmonoIncl _ _).mp
  have hcomp : (nonSingularMap φ).f ≫ (nonSingularIncl F).f =
      (nonSingularIncl E).f ≫ T.map φ.f :=
    congrArg WeakComonad.Coalgebra.Hom.f (nonSingularMap_comp_incl φ)
  have hzero : (nonSingularIncl E).f ≫ T.map φ.f = 0 := by
    rw [hφ, addCommGrpCatTangent_T_map_zero]
    exact Limits.comp_zero
  exact hcomp.trans (hzero.trans Limits.zero_comp.symm)

/-- For `zeroLiftInt` in `AddCommGrpCat.{u}`, `(nonSingularFunctor _).map (η.app zeroLiftInt)`
fails to equal `η.app (nonSingularObj zeroLiftInt)` — directly witnessing failure of the right
monad unit law for `nonSingularFunctor`. -/
theorem nonSingularFunctor_map_nonSingularUnit_zeroLiftInt_ne :
    let := hasNonSingularEqualizersAddCommGrpCat.{u}
    (nonSingularFunctor AddCommGrpCat.{u}).map ((nonSingularUnit AddCommGrpCat.{u}).app
      zeroLiftInt.{u}) ≠
      (nonSingularUnit AddCommGrpCat.{u}).app
        ((nonSingularFunctor AddCommGrpCat.{u}).obj zeroLiftInt.{u}) := by
  intro _ heq
  have hη0 : ((nonSingularUnit AddCommGrpCat.{u}).app zeroLiftInt.{u}).f = 0 :=
    hom_f_eq_zero_of_zeroLiftInt (isNonSingular_nonSingularObj zeroLiftInt.{u}) _
  have hmap0 : ((nonSingularFunctor AddCommGrpCat.{u}).map
      ((nonSingularUnit AddCommGrpCat.{u}).app zeroLiftInt.{u})).f = 0 :=
    nonSingularMap_f_eq_zero_of_f_eq_zero _ hη0
  have hunit0 : ((nonSingularUnit AddCommGrpCat.{u}).app (nonSingularObj zeroLiftInt.{u})).f =
      0 := (congrArg WeakComonad.Coalgebra.Hom.f heq).symm.trans hmap0
  have hid : ((nonSingularUnit AddCommGrpCat.{u}).app (nonSingularObj zeroLiftInt.{u})).f ≫
      (inv ((nonSingularUnit AddCommGrpCat.{u}).app (nonSingularObj zeroLiftInt.{u}))).f =
      𝟙 (nonSingularObj zeroLiftInt.{u}).A :=
    congrArg WeakComonad.Coalgebra.Hom.f
      (IsIso.hom_inv_id ((nonSingularUnit AddCommGrpCat.{u}).app (nonSingularObj zeroLiftInt.{u})))
  have hcomp := congrArg (· ≫ (inv ((nonSingularUnit AddCommGrpCat.{u}).app
    (nonSingularObj zeroLiftInt.{u}))).f) hunit0
  rw [hid, Limits.zero_comp] at hcomp
  exact id_ne_zero_nonSingularObj_zeroLiftInt.{u} hcomp

/-- **Refutation of the monad claim for `nonSingularFunctor`**: on `AddCommGrpCat.{u}` (which
satisfies `HasNonSingularEqualizers`), there does *not* exist any `Monad` structure on
`Lift AddCommGrpCat.{u}` whose underlying endofunctor is `nonSingularFunctor AddCommGrpCat.{u}`.
-/
theorem not_exists_monad_nonSingularFunctor :
    let := hasNonSingularEqualizersAddCommGrpCat.{u}
    ¬ ∃ M : Monad (Lift AddCommGrpCat.{u}),
        M.toFunctor = nonSingularFunctor AddCommGrpCat.{u} := by
  intro _
  rintro ⟨M, hM⟩
  have hobj : M.obj zeroLiftInt.{u} = nonSingularObj zeroLiftInt.{u} :=
    congrArg (fun F : Lift AddCommGrpCat.{u} ⥤ Lift AddCommGrpCat.{u} ↦ F.obj zeroLiftInt.{u}) hM
  have hnsM : (M.obj zeroLiftInt.{u}).IsNonSingular := by
    rw [hobj]
    exact isNonSingular_nonSingularObj zeroLiftInt.{u}
  have hη0 : (M.η.app zeroLiftInt.{u}).f = 0 :=
    hom_f_eq_zero_of_zeroLiftInt hnsM (M.η.app zeroLiftInt.{u})
  have hmap0 : (M.map (M.η.app zeroLiftInt.{u})).f = 0 := by
    cases M with
    | mk F η μ assoc lu ru =>
      dsimp at hM hη0 ⊢
      subst hM
      exact nonSingularMap_f_eq_zero_of_f_eq_zero (η.app zeroLiftInt.{u}) hη0
  have hru := congrArg WeakComonad.Coalgebra.Hom.f (M.right_unit zeroLiftInt.{u})
  change (M.map (M.η.app zeroLiftInt.{u})).f ≫ (M.μ.app zeroLiftInt.{u}).f =
    𝟙 (M.obj zeroLiftInt.{u}).A at hru
  rw [hmap0, Limits.zero_comp] at hru
  have hru' : (𝟙 (nonSingularObj zeroLiftInt.{u}).A) = 0 := by
    have he : (M.obj zeroLiftInt.{u}).A = (nonSingularObj zeroLiftInt.{u}).A :=
      congrArg WeakComonad.Coalgebra.A hobj
    rw [← he]
    exact hru.symm
  exact id_ne_zero_nonSingularObj_zeroLiftInt.{u} hru'

/-- **Stronger refutation**: on `AddCommGrpCat.{u}`, no idempotent monad `M` on
`Lift AddCommGrpCat.{u}` whose `M`-local objects are the non-singular lifts can send
`zeroLiftInt` to a lift whose underlying object is isomorphic to the equalizer
`(nonSingularObj zeroLiftInt).A` (in fact any such idempotent monad must satisfy
`𝟙 (M.obj zeroLiftInt).A = 0`). -/
theorem not_exists_idempotentMonad_nonSingularObj_iso :
    let := hasNonSingularEqualizersAddCommGrpCat.{u}
    ¬ ∃ M : Monad (Lift AddCommGrpCat.{u}),
        M.IsIdempotent ∧
        (∀ E : Lift AddCommGrpCat.{u}, M.isLocalObj E ↔ E.IsNonSingular) ∧
        Nonempty ((M.obj zeroLiftInt.{u}).A ≅ (nonSingularObj zeroLiftInt.{u}).A) := by
  intro _
  rintro ⟨M, hIdemp, hLocal, ⟨e⟩⟩
  have hns : (M.obj zeroLiftInt.{u}).IsNonSingular :=
    (hLocal (M.obj zeroLiftInt.{u})).mp (M.isLocalObj_obj zeroLiftInt.{u})
  have hη0 : (M.η.app zeroLiftInt.{u}).f = 0 :=
    hom_f_eq_zero_of_zeroLiftInt hns (M.η.app zeroLiftInt.{u})
  let adj := M.localReflectorAdjunction
  let L0 : M.LocalSubcategory := M.localReflector.obj zeroLiftInt.{u}
  have hHom : (adj.homEquiv zeroLiftInt.{u} L0) (𝟙 L0) = M.η.app zeroLiftInt.{u} := by
    rw [Adjunction.homEquiv_unit]
    simp [adj, L0]
  let zEnd : L0 ⟶ L0 :=
    ⟨{ f := 0
       h := by
         change L0.obj.a ≫ T.map (0 : L0.obj.A ⟶ L0.obj.A) = 0 ≫ L0.obj.a
         rw [addCommGrpCatTangent_T_map_zero, Limits.comp_zero, Limits.zero_comp] }⟩
  have hHomZ : (adj.homEquiv zeroLiftInt.{u} L0) zEnd = M.η.app zeroLiftInt.{u} := by
    rw [Adjunction.homEquiv_unit]
    apply WeakComonad.Coalgebra.Hom.ext
    change (M.η.app zeroLiftInt.{u}).f ≫ (0 : (M.obj zeroLiftInt.{u}).A ⟶ _) =
      (M.η.app zeroLiftInt.{u}).f
    rw [Limits.comp_zero, hη0]
  have hId0 : (𝟙 (M.obj zeroLiftInt.{u}).A) = 0 :=
    congrArg (fun g : L0 ⟶ L0 ↦ g.hom.f)
      ((adj.homEquiv zeroLiftInt.{u} L0).injective (hHom.trans hHomZ.symm))
  exact id_ne_zero_nonSingularObj_zeroLiftInt.{u} (by
    calc 𝟙 (nonSingularObj zeroLiftInt.{u}).A = e.inv ≫ 𝟙 _ ≫ e.hom := by simp
      _ = e.inv ≫ 0 ≫ e.hom := by rw [hId0]
      _ = 0 := by simp)

end AddCommGrpWitnesses

private inductive TrivialNonSingCat : Type u
  | pt

private noncomputable instance instCategoryTrivialNonSingCat :
    Category.{v} TrivialNonSingCat.{u} where
  Hom _ _ := PUnit.{v + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private noncomputable instance instTangentCategoryTrivialNonSingCat :
    TangentCategory TrivialNonSingCat.{u} where
  T := 𝟭 TrivialNonSingCat.{u}
  p := 𝟙 (𝟭 TrivialNonSingCat.{u})
  zero := 𝟙 (𝟭 TrivialNonSingCat.{u})
  T₂ := 𝟭 TrivialNonSingCat.{u}
  π₀ := 𝟙 (𝟭 TrivialNonSingCat.{u})
  π₁ := 𝟙 (𝟭 TrivialNonSingCat.{u})
  isPullback_T₂ _ := IsPullback.id_vert (𝟙 _)
  add := 𝟙 (𝟭 TrivialNonSingCat.{u})
  ℓ := 𝟙 (𝟭 TrivialNonSingCat.{u})
  c := 𝟙 (𝟭 TrivialNonSingCat.{u})
  hasWidePullback _ _ :=
    ⟨⟨{ pt := .pt, π := ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ rfl⟩ },
      { lift := fun _ ↦ PUnit.unit, fac := fun _ _ ↦ rfl, uniq := fun _ _ _ ↦ rfl }⟩⟩
  preservesWidePullback _ _ _ :=
    ⟨fun _ ↦ ⟨{ lift := fun _ ↦ PUnit.unit, fac := fun _ _ ↦ rfl, uniq := fun _ _ _ ↦ rfl }⟩⟩
  zero_proj _ := rfl
  add_proj _ := rfl
  add_comm _ := rfl
  add_zero_id _ := rfl
  add_assoc _ _ _ _ _ := rfl
  c_c _ := rfl
  c_yang_baxter _ := rfl
  c_proj _ := rfl
  zero_c _ := rfl
  add_c _ := rfl
  ℓ_proj _ := rfl
  zero_ℓ _ := rfl
  add_ℓ _ := rfl
  ℓ_coassoc _ := rfl
  ℓ_c _ := rfl
  c_ℓ _ := rfl
  isPullback_μ _ _ := IsPullback.id_vert (𝟙 _)

private noncomputable instance instHasNonSingularEqualizersTrivialNonSingCat :
    HasNonSingularEqualizers TrivialNonSingCat.{u} where
  equalizerFork E := Fork.ofι (𝟙 E.A) rfl
  isLimitIter _ _ :=
    { lift := fun _ ↦ PUnit.unit, fac := fun _ _ ↦ rfl, uniq := fun _ _ _ ↦ rfl }

end CategoryTheory.TangentCategory.Lift
