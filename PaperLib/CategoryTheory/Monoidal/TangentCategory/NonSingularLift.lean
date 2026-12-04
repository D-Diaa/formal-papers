/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.TangentCategory.Lift

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Non-Singular Lifts in Tangent Categories

This module develops **non-singular lifts** in a tangent category `C` following Grabowski–Rotkiewicz
(2009) and MacAdam (Ch. 2, §2.3): the non-singular fork `(T(e_E), e_{F(E)})` of a lift `E`, the
`T`-equalizer non-singularity predicate `IsNonSingular`, monicity and isomorphism invariance, the
full subcategory `NonSingularLift C`, presentation of non-singular lifts as `T`-equalizers inside
`(free C).obj E.A`, and closure under trivial lifts, free lifts, `tangentEndofunctor`, and
`T`-limits in `Lift C`.

## Main declarations

* `CategoryTheory.TangentCategory.Lift.freeIdemp`,
  `CategoryTheory.TangentCategory.Lift.liftIdemp`,
  `CategoryTheory.TangentCategory.Lift.nonSingularFork`,
  `CategoryTheory.TangentCategory.Lift.IsNonSingular`,
  `CategoryTheory.TangentCategory.Lift.NonSingularLift`: the non-singular fork of a lift, the
  `T`-equalizer non-singularity predicate, monicity of non-singular lifts, closure under
  isomorphisms, and the full subcategory `NonSingularLift C` of non-singular lifts.
* `CategoryTheory.TangentCategory.Lift.nonSingularLiftFork`,
  `CategoryTheory.TangentCategory.Lift.isLimitNonSingularLiftForkIter`: every non-singular lift
  `E` presents `E` as a `T`-equalizer inside `(free C).obj E.A` in `Lift C`.
* `CategoryTheory.TangentCategory.Lift.isNonSingular_trivial`,
  `CategoryTheory.TangentCategory.Lift.isNonSingular_free`,
  `CategoryTheory.TangentCategory.Lift.isNonSingular_tangentEndofunctor`,
  `CategoryTheory.TangentCategory.Lift.isNonSingular_isLimit`,
  `CategoryTheory.TangentCategory.Lift.isNonSingular_liftCone`,
  `CategoryTheory.TangentCategory.Lift.isNonSingular_isEqualizer`,
  `CategoryTheory.TangentCategory.Lift.isNonSingular_isBinaryProduct`,
  `CategoryTheory.TangentCategory.Lift.isNonSingular_isTerminal`: closure of non-singular lifts
  under trivial lifts, free lifts, `tangentEndofunctor`, and `T`-limits in `Lift C`.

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

end IterConeHelpers

section NonSingularDefinition

variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- The free-lift idempotent `e_{F(E.A)} = p_{E.A} ≫ zero_{E.A}` on `T E.A`. -/
@[expose]
def freeIdemp (E : Lift C) : T.obj E.A ⟶ T.obj E.A :=
  ((naturalIdempotent C).app ((free C).obj E.A)).f

/-- Definitional characterization of `Lift.freeIdemp`. -/
theorem freeIdemp_def (E : Lift C) :
    freeIdemp E = ((naturalIdempotent C).app ((free C).obj E.A)).f := rfl

/-- The free-lift idempotent simplifies to `p.app E.A ≫ zero.app E.A`. -/
@[simp]
theorem freeIdemp_eq (E : Lift C) : freeIdemp E = p.app E.A ≫ zero.app E.A :=
  naturalIdempotent_free_f E.A

/-- The tangent-image idempotent `T(e_E) = T(E.a ≫ p_{E.A})` on `T E.A`. -/
@[expose]
def liftIdemp (E : Lift C) : T.obj E.A ⟶ T.obj E.A :=
  T.map (((naturalIdempotent C).app E).f)

/-- Definitional characterization of `Lift.liftIdemp`. -/
theorem liftIdemp_def (E : Lift C) :
    liftIdemp E = T.map (((naturalIdempotent C).app E).f) := rfl

/-- The tangent-image idempotent expands as `T.map E.a ≫ T.map (p.app E.A)`. -/
@[simp]
theorem liftIdemp_eq (E : Lift C) : liftIdemp E = T.map E.a ≫ T.map (p.app E.A) := by
  rw [liftIdemp_def, naturalIdempotent_app_f, T.map_comp]

/-- Every lift `E` equalizes `liftIdemp E` and `freeIdemp E`. -/
@[reassoc]
theorem lift_fork_eq (E : Lift C) : E.a ≫ liftIdemp E = E.a ≫ freeIdemp E := by
  rw [liftIdemp_eq, freeIdemp_eq, ← Category.assoc, ← coassoc_eq E, Category.assoc, ℓ_proj E.A]

/-- The canonical fork `E.A ⟶ T E.A ⇉ T E.A` associated with a lift `E`. -/
@[expose]
def nonSingularFork (E : Lift C) : Fork (liftIdemp E) (freeIdemp E) :=
  Fork.ofι E.a (lift_fork_eq E)

/-- Definitional characterization of `Lift.nonSingularFork`. -/
theorem nonSingularFork_def (E : Lift C) :
    nonSingularFork E = Fork.ofι E.a (lift_fork_eq E) := rfl

/-- The cone point of `nonSingularFork E` is `E.A`. -/
@[simp]
theorem nonSingularFork_pt (E : Lift C) : (nonSingularFork E).pt = E.A := rfl

/-- The equalizer inclusion of `nonSingularFork E` is `E.a`. -/
@[simp]
theorem nonSingularFork_ι (E : Lift C) : (nonSingularFork E).ι = E.a := rfl

/-- A lift `E : Lift C` is *non-singular* if `nonSingularFork E` is a `T`-equalizer, meaning
`(iter T k).mapCone (nonSingularFork E)` is a limit cone in `C` for every `k : ℕ`. -/
class IsNonSingular (E : Lift C) : Prop where
  /-- Every iterate `iter T k` sends `nonSingularFork E` to a limit cone in `C`. -/
  isLimit_iter : ∀ k : ℕ, Nonempty (IsLimit ((iter T k).mapCone (nonSingularFork E)))

/-- Extract a chosen limit witness for `(iter T k).mapCone (nonSingularFork E)`. -/
@[expose]
noncomputable def isLimitIter (E : Lift C) [hE : E.IsNonSingular] (k : ℕ) :
    IsLimit ((iter T k).mapCone (nonSingularFork E)) :=
  Classical.choice (hE.isLimit_iter k)

/-- Every non-singular lift has `nonSingularFork E` as a limit fork in `C`. -/
@[expose]
noncomputable def isLimitNonSingularFork (E : Lift C) [E.IsNonSingular] :
    IsLimit (nonSingularFork E) :=
  IsLimit.equivOfNatIsoOfIso
    (Functor.rightUnitor (parallelPair (liftIdemp E) (freeIdemp E)))
    ((iter T 0).mapCone (nonSingularFork E))
    (nonSingularFork E)
    (Cone.ext (Iso.refl (nonSingularFork E).pt) fun j ↦ by
      have hl : (((iter T 0).mapCone (nonSingularFork E)).π.app j ≫
          (Functor.rightUnitor (parallelPair (liftIdemp E) (freeIdemp E))).hom.app j) =
          (nonSingularFork E).π.app j :=
        Category.comp_id _
      exact hl.trans (Category.id_comp _).symm)
    (isLimitIter E 0)

/-- Propositional limit witness for `nonSingularFork E` of a non-singular lift. -/
theorem nonempty_isLimit_nonSingularFork (E : Lift C) [E.IsNonSingular] :
    Nonempty (IsLimit (nonSingularFork E)) :=
  ⟨isLimitNonSingularFork E⟩

/-- Characterization of `IsNonSingular E` via `Fork.ofι ((iter T k).map E.a)` for all `k : ℕ`. -/
theorem isNonSingular_iff_forall_fork (E : Lift C) :
    E.IsNonSingular ↔
      ∀ k : ℕ, Nonempty (IsLimit (Fork.ofι ((iter T k).map E.a)
        (by simp only [← Functor.map_comp, lift_fork_eq]) :
        Fork ((iter T k).map (liftIdemp E)) ((iter T k).map (freeIdemp E)))) := by
  constructor
  · intro hE k
    exact ⟨(isLimitMapConeForkEquiv (iter T k) (lift_fork_eq E)) (hE.isLimit_iter k).some⟩
  · intro h
    refine ⟨fun k ↦ ?_⟩
    exact ⟨(isLimitMapConeForkEquiv (iter T k) (lift_fork_eq E)).symm (h k).some⟩

/-- Elementwise universal characterization of `IsNonSingular E` across all `iter T k`. -/
theorem isNonSingular_iff_existsUnique (E : Lift C) :
    E.IsNonSingular ↔
      ∀ (k : ℕ) {W : C} (u : W ⟶ (iter T k).obj (T.obj E.A)),
        u ≫ (iter T k).map (liftIdemp E) = u ≫ (iter T k).map (freeIdemp E) →
          ∃! l : W ⟶ (iter T k).obj E.A, l ≫ (iter T k).map E.a = u := by
  rw [isNonSingular_iff_forall_fork]
  constructor
  · intro h k W u hu
    exact Fork.IsLimit.existsUnique (h k).some u hu
  · intro h k
    refine ⟨Fork.IsLimit.ofExistsUnique fun s ↦ ?_⟩
    exact h k s.ι s.condition

/-- Construct `IsNonSingular E` from unique factorizations for every `k : ℕ`. -/
theorem IsNonSingular.mk_of_existsUnique {E : Lift C}
    (h : ∀ (k : ℕ) {W : C} (u : W ⟶ (iter T k).obj (T.obj E.A)),
      u ≫ (iter T k).map (liftIdemp E) = u ≫ (iter T k).map (freeIdemp E) →
        ∃! l : W ⟶ (iter T k).obj E.A, l ≫ (iter T k).map E.a = u) :
    E.IsNonSingular :=
  (isNonSingular_iff_existsUnique E).mpr h

/-- For a non-singular lift `E`, `(iter T k).map E.a` is a monomorphism for every `k : ℕ`. -/
theorem isMono_iter_lift_of_isNonSingular (E : Lift C) [E.IsNonSingular] (k : ℕ) :
    Mono ((iter T k).map E.a) := by
  have hfork : IsLimit (Fork.ofι ((iter T k).map E.a)
      (by simp only [← Functor.map_comp, lift_fork_eq]) :
      Fork ((iter T k).map (liftIdemp E)) ((iter T k).map (freeIdemp E))) :=
    (isLimitMapConeForkEquiv (iter T k) (lift_fork_eq E)) (isLimitIter E k)
  simpa using mono_of_isLimit_fork hfork

/-- For a non-singular lift `E`, the structure morphism `E.a` is a monomorphism. -/
theorem isMono_lift_of_isNonSingular (E : Lift C) [E.IsNonSingular] : Mono E.a :=
  mono_of_isLimit_fork (isLimitNonSingularFork E)

variable (C) in
/-- The `ObjectProperty` on `Lift C` picking out the non-singular lifts. -/
@[expose]
def isNonSingularObjectProperty : ObjectProperty (Lift C) :=
  fun E ↦ E.IsNonSingular

/-- Definitional characterization of `Lift.isNonSingularObjectProperty`. -/
theorem isNonSingularObjectProperty_def :
    isNonSingularObjectProperty C = fun E : Lift C ↦ E.IsNonSingular := rfl

/-- Membership in `isNonSingularObjectProperty C` is `E.IsNonSingular`. -/
@[simp, grind =]
theorem isNonSingularObjectProperty_iff (E : Lift C) :
    isNonSingularObjectProperty C E ↔ E.IsNonSingular := Iff.rfl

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

/-- Non-singularity is invariant under isomorphisms in `Lift C`. -/
instance instIsClosedUnderIsomorphismsIsNonSingularObjectProperty :
    (isNonSingularObjectProperty C).IsClosedUnderIsomorphisms where
  of_iso {E F} e hE := by
    rw [isNonSingularObjectProperty_iff] at hE ⊢
    rw [isNonSingular_iff_forall_fork] at hE ⊢
    intro k
    let eA : (iter T k).obj E.A ≅ (iter T k).obj F.A := (iter T k).mapIso ((forget C).mapIso e)
    let eTA : (iter T k).obj (T.obj E.A) ≅ (iter T k).obj (T.obj F.A) :=
      (iter T k).mapIso (T.mapIso ((forget C).mapIso e))
    refine ⟨Fork.isLimitOfIsos _ (hE k).some _ eTA eTA eA ?_ ?_ ?_⟩
    · change (iter T k).map (T.map e.hom.f) ≫ (iter T k).map (liftIdemp F) =
        (iter T k).map (liftIdemp E) ≫ (iter T k).map (T.map e.hom.f)
      rw [← (iter T k).map_comp, naturalIdempotent_map_free_eq e.hom, (iter T k).map_comp]
    · change (iter T k).map (T.map e.hom.f) ≫ (iter T k).map (freeIdemp F) =
        (iter T k).map (freeIdemp E) ≫ (iter T k).map (T.map e.hom.f)
      rw [← (iter T k).map_comp, freeIdemp_naturality e.hom, (iter T k).map_comp]
    · change (iter T k).map e.hom.f ≫ (iter T k).map F.a =
        (iter T k).map E.a ≫ (iter T k).map (T.map e.hom.f)
      rw [← (iter T k).map_comp, ← hom_h e.hom, (iter T k).map_comp]

/-- Two isomorphic lifts are simultaneously non-singular. -/
theorem isNonSingular_iff_of_iso {E F : Lift C} (e : E ≅ F) :
    E.IsNonSingular ↔ F.IsNonSingular :=
  (isNonSingularObjectProperty C).prop_iff_of_iso e

variable (C) in
/-- The full subcategory of `Lift C` spanned by the non-singular lifts. -/
abbrev NonSingularLift : Type max u v :=
  (isNonSingularObjectProperty C).FullSubcategory

namespace NonSingularLift

variable (C) in
/-- The fully faithful forgetful inclusion `NonSingularLift C ⥤ Lift C`. -/
abbrev forget : NonSingularLift C ⥤ Lift C :=
  (isNonSingularObjectProperty C).ι

/-- Every object of `NonSingularLift C` is non-singular. -/
instance instIsNonSingularObj (E : NonSingularLift C) : E.obj.IsNonSingular :=
  E.property

/-- Package a non-singular lift `E` as an object of `NonSingularLift C`. -/
@[expose]
def mk (E : Lift C) [hE : E.IsNonSingular] : NonSingularLift C :=
  ⟨E, hE⟩

/-- Definitional characterization of `NonSingularLift.mk`. -/
theorem mk_def (E : Lift C) [hE : E.IsNonSingular] :
    mk E = ⟨E, hE⟩ := rfl

/-- Underlying lift of `NonSingularLift.mk E`. -/
@[simp]
theorem mk_obj (E : Lift C) [E.IsNonSingular] : (mk E).obj = E := rfl

end NonSingularLift

end NonSingularDefinition

section LiftEqualizer

variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- In `Lift C`, `(lambdaNat C).app E` equalizes `(free C).map ((naturalIdempotent C).app E).f`
and `(naturalIdempotent C).app ((free C).obj E.A)`. -/
@[reassoc]
theorem nonSingularLiftFork_eq (E : Lift C) :
    (lambdaNat C).app E ≫ (free C).map (((naturalIdempotent C).app E).f) =
      (lambdaNat C).app E ≫ (naturalIdempotent C).app ((free C).obj E.A) := by
  apply WeakComonad.Coalgebra.Hom.ext
  have h1 : ((lambdaNat C).app E ≫ (free C).map (((naturalIdempotent C).app E).f)).f =
      E.a ≫ liftIdemp E := by
    have hc : ((lambdaNat C).app E ≫ (free C).map (((naturalIdempotent C).app E).f)).f =
        ((lambdaNat C).app E).f ≫ ((free C).map (((naturalIdempotent C).app E).f)).f := rfl
    rw [hc, lambdaNat_app_f]
    rfl
  have h2 : ((lambdaNat C).app E ≫ (naturalIdempotent C).app ((free C).obj E.A)).f =
      E.a ≫ freeIdemp E := by
    have hc : ((lambdaNat C).app E ≫ (naturalIdempotent C).app ((free C).obj E.A)).f =
        ((lambdaNat C).app E).f ≫ ((naturalIdempotent C).app ((free C).obj E.A)).f := rfl
    rw [hc, lambdaNat_app_f]
    rfl
  exact h1.trans ((lift_fork_eq E).trans h2.symm)

/-- The canonical fork in `Lift C` with vertex `E`, inclusion `(lambdaNat C).app E`, and
parallel pair
`((free C).map (((naturalIdempotent C).app E).f), (naturalIdempotent C).app ((free C).obj E.A))`
in `(free C).obj E.A`. -/
@[expose]
def nonSingularLiftFork (E : Lift C) :
    Fork ((free C).map (((naturalIdempotent C).app E).f))
      ((naturalIdempotent C).app ((free C).obj E.A)) :=
  Fork.ofι ((lambdaNat C).app E) (nonSingularLiftFork_eq E)

/-- Definitional characterization of `Lift.nonSingularLiftFork`. -/
theorem nonSingularLiftFork_def (E : Lift C) :
    nonSingularLiftFork E = Fork.ofι ((lambdaNat C).app E) (nonSingularLiftFork_eq E) := rfl

/-- The cone point of `nonSingularLiftFork E` is `E`. -/
@[simp]
theorem nonSingularLiftFork_pt (E : Lift C) : (nonSingularLiftFork E).pt = E := rfl

/-- The equalizer inclusion of `nonSingularLiftFork E` is `(lambdaNat C).app E`. -/
@[simp]
theorem nonSingularLiftFork_ι (E : Lift C) :
    (nonSingularLiftFork E).ι = (lambdaNat C).app E := rfl

private noncomputable def isLimitMapForgetNonSingularLiftFork (E : Lift C) [E.IsNonSingular]
    (k : ℕ) :
    IsLimit ((iter T k).mapCone ((forget C).mapCone (nonSingularLiftFork E))) := by
  let f₀ := (free C).map (((naturalIdempotent C).app E).f)
  let f₁ := (naturalIdempotent C).app ((free C).obj E.A)
  let eDiag : parallelPair f₀ f₁ ⋙ forget C ≅ parallelPair (liftIdemp E) (freeIdemp E) :=
    parallelPair.ext (Iso.refl (T.obj E.A)) (Iso.refl (T.obj E.A))
      (by simp [f₀, liftIdemp_def]) (by simp [f₁, freeIdemp_def])
  let eDiagIter : (parallelPair f₀ f₁ ⋙ forget C) ⋙ iter T k ≅
      parallelPair (liftIdemp E) (freeIdemp E) ⋙ iter T k :=
    Functor.isoWhiskerRight eDiag (iter T k)
  refine (IsLimit.equivOfNatIsoOfIso eDiagIter
    ((iter T k).mapCone ((forget C).mapCone (nonSingularLiftFork E)))
    ((iter T k).mapCone (nonSingularFork E))
    (Cone.ext (Iso.refl ((iter T k).obj E.A)) fun j ↦ by
      cases j
      · have h0 : ((forget C).mapCone (nonSingularLiftFork E)).π.app .zero = E.a :=
          lambdaNat_app_f E
        have h1 : eDiag.hom.app .zero = 𝟙 (T.obj E.A) := rfl
        have hlhs : ((iter T k).mapCone ((forget C).mapCone (nonSingularLiftFork E))).π.app .zero ≫
            eDiagIter.hom.app .zero = (iter T k).map E.a := by
          change (iter T k).map (((forget C).mapCone (nonSingularLiftFork E)).π.app .zero) ≫
            (iter T k).map (eDiag.hom.app .zero) = (iter T k).map E.a
          rw [← (iter T k).map_comp]
          exact congrArg (iter T k).map (by
            exact (Category.comp_id _).trans h0)
        exact hlhs.trans (Category.id_comp _).symm
      · have h0 : ((forget C).mapCone (nonSingularLiftFork E)).π.app .one = E.a ≫ liftIdemp E := by
          have hc : ((lambdaNat C).app E ≫ f₀).f = ((lambdaNat C).app E).f ≫ f₀.f := rfl
          exact hc.trans (by rw [lambdaNat_app_f]; rfl)
        have hlhs : ((iter T k).mapCone ((forget C).mapCone (nonSingularLiftFork E))).π.app .one ≫
            eDiagIter.hom.app .one = (iter T k).map (E.a ≫ liftIdemp E) := by
          change (iter T k).map (((forget C).mapCone (nonSingularLiftFork E)).π.app .one) ≫
            (iter T k).map (eDiag.hom.app .one) = (iter T k).map (E.a ≫ liftIdemp E)
          rw [← (iter T k).map_comp]
          exact congrArg (iter T k).map (by
            exact (Category.comp_id _).trans h0)
        exact hlhs.trans (Category.id_comp _).symm)).symm
    (isLimitIter E k)

/-- If `E` is non-singular, then `nonSingularLiftFork E` is preserved as a limit cone by every
iterate `iter (tangentEndofunctor C) k`. -/
@[expose]
noncomputable def isLimitNonSingularLiftForkIter (E : Lift C) [E.IsNonSingular] (k : ℕ) :
    IsLimit ((iter (tangentEndofunctor C) k).mapCone (nonSingularLiftFork E)) :=
  let mkForget : ∀ m : ℕ,
      IsLimit ((iter T m).mapCone ((forget C).mapCone (nonSingularLiftFork E))) := fun m ↦ by
    let f₀ := (free C).map (((naturalIdempotent C).app E).f)
    let f₁ := (naturalIdempotent C).app ((free C).obj E.A)
    let eDiag : parallelPair f₀ f₁ ⋙ forget C ≅ parallelPair (liftIdemp E) (freeIdemp E) :=
      parallelPair.ext (Iso.refl (T.obj E.A)) (Iso.refl (T.obj E.A))
        (by simp [f₀, liftIdemp_def]) (by simp [f₁, freeIdemp_def])
    let eDiagIter : (parallelPair f₀ f₁ ⋙ forget C) ⋙ iter T m ≅
        parallelPair (liftIdemp E) (freeIdemp E) ⋙ iter T m :=
      Functor.isoWhiskerRight eDiag (iter T m)
    refine (IsLimit.equivOfNatIsoOfIso eDiagIter
      ((iter T m).mapCone ((forget C).mapCone (nonSingularLiftFork E)))
      ((iter T m).mapCone (nonSingularFork E))
      (Cone.ext (Iso.refl ((iter T m).obj E.A)) fun j ↦ by
        cases j
        · have h0 : ((forget C).mapCone (nonSingularLiftFork E)).π.app .zero = E.a :=
            lambdaNat_app_f E
          have hlhs : ((iter T m).mapCone ((forget C).mapCone (nonSingularLiftFork E))).π.app
              .zero ≫ eDiagIter.hom.app .zero = (iter T m).map E.a := by
            change (iter T m).map (((forget C).mapCone (nonSingularLiftFork E)).π.app .zero) ≫
              (iter T m).map (eDiag.hom.app .zero) = (iter T m).map E.a
            rw [← (iter T m).map_comp]
            exact congrArg (iter T m).map ((Category.comp_id _).trans h0)
          exact hlhs.trans (Category.id_comp _).symm
        · have h0 :
              ((forget C).mapCone (nonSingularLiftFork E)).π.app .one = E.a ≫ liftIdemp E := by
            have hc : ((lambdaNat C).app E ≫ f₀).f = ((lambdaNat C).app E).f ≫ f₀.f := rfl
            exact hc.trans (by rw [lambdaNat_app_f]; rfl)
          have hlhs : ((iter T m).mapCone ((forget C).mapCone (nonSingularLiftFork E))).π.app
              .one ≫ eDiagIter.hom.app .one = (iter T m).map (E.a ≫ liftIdemp E) := by
            change (iter T m).map (((forget C).mapCone (nonSingularLiftFork E)).π.app .one) ≫
              (iter T m).map (eDiag.hom.app .one) = (iter T m).map (E.a ≫ liftIdemp E)
            rw [← (iter T m).map_comp]
            exact congrArg (iter T m).map ((Category.comp_id _).trans h0)
          exact hlhs.trans (Category.id_comp _).symm)).symm
      (isLimitIter E m)
  isLimitTangentEndofunctorIterMapCone (nonSingularLiftFork E) k (mkForget k) (mkForget (k + 1))

/-- If `E` is non-singular, then `nonSingularLiftFork E` is a limit fork in `Lift C`. -/
@[expose]
noncomputable def isLimitNonSingularLiftFork (E : Lift C) [E.IsNonSingular] :
    IsLimit (nonSingularLiftFork E) :=
  IsLimit.equivOfNatIsoOfIso
    (Functor.rightUnitor _)
    ((iter (tangentEndofunctor C) 0).mapCone (nonSingularLiftFork E))
    (nonSingularLiftFork E)
    (Cone.ext (Iso.refl E) fun j ↦ by
      have hl : ((iter (tangentEndofunctor C) 0).mapCone (nonSingularLiftFork E)).π.app j ≫
          (Functor.rightUnitor _).hom.app j = (nonSingularLiftFork E).π.app j :=
        Category.comp_id _
      exact hl.trans (Category.id_comp _).symm)
    (isLimitNonSingularLiftForkIter E 0)

/-- Propositional `T`-equalizer witness for `nonSingularLiftFork E` when `E` is non-singular. -/
theorem nonSingularLiftFork_isLimit_iter (E : Lift C) [E.IsNonSingular] (k : ℕ) :
    Nonempty (IsLimit ((iter (tangentEndofunctor C) k).mapCone (nonSingularLiftFork E))) :=
  ⟨isLimitNonSingularLiftForkIter E k⟩

/-- Propositional limit witness for `nonSingularLiftFork E` when `E` is non-singular. -/
theorem nonSingularLiftFork_isLimit (E : Lift C) [E.IsNonSingular] :
    Nonempty (IsLimit (nonSingularLiftFork E)) :=
  ⟨isLimitNonSingularLiftFork E⟩

end LiftEqualizer

section ClosureProperties

variable {C : Type u} [Category.{v} C] [TangentCategory C]

/-- Every trivial lift `(X, zero.app X)` is non-singular. -/
theorem isNonSingular_trivial (X : C) : (trivial X).IsNonSingular := by
  refine IsNonSingular.mk_of_existsUnique fun k {W} u hu ↦ ?_
  have hlift : liftIdemp (trivial X) = 𝟙 (T.obj X) := by
    have ht : ((naturalIdempotent C).app (trivial X)).f = 𝟙 X := naturalIdempotent_trivial_f X
    exact (congrArg T.map ht).trans (T.map_id X)
  have h1 : (iter T k).map (liftIdemp (trivial X)) = 𝟙 ((iter T k).obj (T.obj X)) :=
    (congrArg (iter T k).map hlift).trans ((iter T k).map_id (T.obj X))
  have h2 : (iter T k).map (freeIdemp (trivial X)) =
      (iter T k).map (p.app X) ≫ (iter T k).map (zero.app X) :=
    (congrArg (iter T k).map (freeIdemp_eq (trivial X))).trans
      ((iter T k).map_comp (p.app X) (zero.app X))
  have hu' : (u ≫ (iter T k).map (p.app X)) ≫ (iter T k).map (zero.app X) = u := by
    have ha : u = u ≫ (iter T k).map (liftIdemp (trivial X)) :=
      (Category.comp_id u).symm.trans (congrArg (u ≫ ·) h1.symm)
    have hb : u ≫ (iter T k).map (freeIdemp (trivial X)) =
        (u ≫ (iter T k).map (p.app X)) ≫ (iter T k).map (zero.app X) :=
      (congrArg (u ≫ ·) h2).trans (Category.assoc _ _ _).symm
    exact (ha.trans (hu.trans hb)).symm
  refine ⟨u ≫ (iter T k).map (p.app X), hu', fun m hm ↦ ?_⟩
  have hzp : (iter T k).map (zero.app X) ≫ (iter T k).map (p.app X) =
      𝟙 ((iter T k).obj X) :=
    ((iter T k).map_comp (zero.app X) (p.app X)).symm.trans
      ((congrArg (iter T k).map (zero_proj X)).trans ((iter T k).map_id X))
  have hm1 : m = (m ≫ (iter T k).map (zero.app X)) ≫ (iter T k).map (p.app X) :=
    (Category.comp_id m).symm.trans
      ((congrArg (m ≫ ·) hzp.symm).trans (Category.assoc _ _ _).symm)
  exact hm1.trans (congrArg (· ≫ (iter T k).map (p.app X)) hm)

/-- Typeclass instance registering non-singularity of every trivial lift. -/
instance instIsNonSingularTrivial (X : C) : (trivial X).IsNonSingular :=
  isNonSingular_trivial X

private lemma ιZeroRight_add (X : C) :
    (isPullback_T₂ X).lift (p.app X ≫ zero.app X) (𝟙 (T.obj X)) (by simp [zero_proj]) ≫
      add.app X = 𝟙 (T.obj X) := by
  let j := (isPullback_T₂ X).lift (p.app X ≫ zero.app X) (𝟙 (T.obj X)) (by simp [zero_proj])
  have hj : j = (isPullback_T₂ X).lift (𝟙 (T.obj X)) (p.app X ≫ zero.app X) (by simp) ≫
      (isPullback_T₂ X).lift (π₁.app X) (π₀.app X) (isPullback_T₂ X).w.symm := by
    apply (isPullback_T₂ X).hom_ext <;> simp [j]
  change j ≫ add.app X = 𝟙 (T.obj X)
  rw [hj, Category.assoc, add_comm, add_zero_id]

private lemma ιZeroRight_comp_μ (X : C) :
    (isPullback_T₂ X).lift (p.app X ≫ zero.app X) (𝟙 (T.obj X)) (by simp [zero_proj]) ≫ μ X =
      ℓ.app X := by
  let j := (isPullback_T₂ X).lift (p.app X ≫ zero.app X) (𝟙 (T.obj X)) (by simp [zero_proj])
  let l₀ := (preserves_T₂_one X).lift (π₀.app X ≫ zero.app (T.obj X))
    (π₁.app X ≫ ℓ.app X) (μ_lift_cond X)
  have hj0 : j ≫ π₀.app X = p.app X ≫ zero.app X := IsPullback.lift_fst _ _ _ _
  have hj1 : j ≫ π₁.app X = 𝟙 (T.obj X) := IsPullback.lift_snd _ _ _ _
  have hl : j ≫ l₀ = ℓ.app X ≫ T.map j := by
    apply (preserves_T₂_one X).hom_ext
    · have hz := zero.naturality (zero.app X)
      dsimp at hz
      rw [Category.assoc, (preserves_T₂_one X).lift_fst, Category.assoc, ← T.map_comp, hj0,
        ← Category.assoc, hj0, Category.assoc, T.map_comp, ℓ_proj_assoc, hz]
    · rw [Category.assoc, (preserves_T₂_one X).lift_snd, Category.assoc, ← T.map_comp, hj1,
        T.map_id, ← Category.assoc, hj1]
      simp
  change j ≫ μ X = ℓ.app X
  rw [μ_def, ← Category.assoc, hl, Category.assoc, ← T.map_comp, ιZeroRight_add, T.map_id]
  simp

/-- Every free lift `(free C).obj X = (T X, ℓ_X)` is non-singular. -/
theorem isNonSingular_free (X : C) : ((free C).obj X).IsNonSingular := by
  refine IsNonSingular.mk_of_existsUnique fun k {W} u hu ↦ ?_
  let u₀ : W ⟶ (iter T k).obj (T.obj (T.obj X)) := u
  have hliftFree : liftIdemp ((free C).obj X) = T.map (p.app X ≫ zero.app X) := by
    rw [liftIdemp_def]
    exact congrArg T.map (naturalIdempotent_free_f X)
  have hfreeFree : freeIdemp ((free C).obj X) = p.app (T.obj X) ≫ zero.app (T.obj X) :=
    freeIdemp_eq ((free C).obj X)
  rw [hliftFree, hfreeFree] at hu
  have hu₀ : u₀ ≫ (iter T k).map (T.map (p.app X ≫ zero.app X)) =
      u₀ ≫ (iter T k).map (p.app (T.obj X) ≫ zero.app (T.obj X)) := hu
  let j : T.obj X ⟶ T₂.obj X :=
    (isPullback_T₂ X).lift (p.app X ≫ zero.app X) (𝟙 (T.obj X)) (by simp [zero_proj])
  have hℓμ : ℓ.app X = j ≫ μ X := (ιZeroRight_comp_μ X).symm
  have hℓpp : ℓ.app X ≫ p.app (T.obj X) ≫ p.app X = p.app X := by
    simp [ℓ_proj_fst_assoc, zero_proj]
  have hmono : ∀ {m₁ m₂ : W ⟶ (iter T k).obj (T.obj X)},
      m₁ ≫ (iter T k).map (ℓ.app X) = m₂ ≫ (iter T k).map (ℓ.app X) → m₁ = m₂ := by
    intro m₁ m₂ hm
    have hpb : m₁ ≫ (iter T k).map j = m₂ ≫ (iter T k).map j := by
      apply (isPullback_μ_iter k X).hom_ext
      · rw [Category.assoc, ← (iter T k).map_comp, ← hℓμ, hm, Category.assoc,
          ← (iter T k).map_comp, ← hℓμ]
      · have hp : m₁ ≫ (iter T k).map (p.app X) = m₂ ≫ (iter T k).map (p.app X) := by
          have := congrArg (· ≫ (iter T k).map (p.app (T.obj X) ≫ p.app X)) hm
          simpa only [Category.assoc, ← (iter T k).map_comp, hℓpp] using this
        have hj0 : j ≫ π₀.app X ≫ p.app X = p.app X := by
          simp [j, zero_proj]
        simpa only [Category.assoc, ← (iter T k).map_comp, hj0] using hp
    have hj1 : j ≫ π₁.app X = 𝟙 (T.obj X) := IsPullback.lift_snd _ _ _ _
    have hfin := congrArg (· ≫ (iter T k).map (π₁.app X)) hpb
    simpa only [Category.assoc, ← (iter T k).map_comp, hj1, (iter T k).map_id,
      Category.comp_id] using hfin
  let b : W ⟶ (iter T k).obj X := u₀ ≫ (iter T k).map (p.app (T.obj X) ≫ p.app X)
  have hTproj : u₀ ≫ (iter T k).map (T.map (p.app X)) = b ≫ (iter T k).map (zero.app X) := by
    have h1 : T.map (p.app X ≫ zero.app X) ≫ T.map (p.app X) = T.map (p.app X) := by
      rw [← T.map_comp, Category.assoc, zero_proj]
      simp
    have h2 : p.app (T.obj X) ≫ zero.app (T.obj X) ≫ T.map (p.app X) =
        (p.app (T.obj X) ≫ p.app X) ≫ zero.app X := by
      have hz := (zero.naturality (p.app X)).symm
      dsimp at hz
      rw [hz, Category.assoc]
    have hcomp := congrArg (· ≫ (iter T k).map (T.map (p.app X))) hu₀
    simp only [Category.assoc, ← (iter T k).map_comp] at hcomp
    rw [h1, h2, (iter T k).map_comp, ← Category.assoc] at hcomp
    exact hcomp
  have hpproj : u₀ ≫ (iter T k).map (p.app (T.obj X)) = b ≫ (iter T k).map (zero.app X) := by
    have h1 : T.map (p.app X ≫ zero.app X) ≫ p.app (T.obj X) =
        (p.app (T.obj X) ≫ p.app X) ≫ zero.app X := by
      have hp := (p.naturality (p.app X ≫ zero.app X)).symm
      dsimp at hp
      rw [← hp, Category.assoc]
    have h2 : p.app (T.obj X) ≫ zero.app (T.obj X) ≫ p.app (T.obj X) = p.app (T.obj X) := by
      simp [zero_proj]
    have hcomp := congrArg (· ≫ (iter T k).map (p.app (T.obj X))) hu₀
    simp only [Category.assoc, ← (iter T k).map_comp] at hcomp
    rw [h1, h2, (iter T k).map_comp, ← Category.assoc] at hcomp
    exact hcomp.symm
  let v : W ⟶ (iter T k).obj (T₂.obj X) := (isPullback_μ_iter k X).lift u₀ b hTproj
  have hvμ : v ≫ (iter T k).map (μ X) = u₀ := (isPullback_μ_iter k X).lift_fst _ _ _
  have hv0p : v ≫ (iter T k).map (π₀.app X ≫ p.app X) = b :=
    (isPullback_μ_iter k X).lift_snd _ _ _
  have hv0 : v ≫ (iter T k).map (π₀.app X) = b ≫ (iter T k).map (zero.app X) := by
    rw [← hpproj, ← hvμ, Category.assoc, ← (iter T k).map_comp, μ_proj_fst]
  let y : W ⟶ (iter T k).obj (T.obj X) := v ≫ (iter T k).map (π₁.app X)
  have hyp : y ≫ (iter T k).map (p.app X) = b := by
    dsimp [y]
    rw [Category.assoc, ← (iter T k).map_comp, ← (isPullback_T₂ X).w, (iter T k).map_comp,
      ← (iter T k).map_comp]
    exact hv0p
  have hyj : y ≫ (iter T k).map j = v := by
    apply (preserves_T₂ k X).hom_ext
    · rw [Category.assoc, ← (iter T k).map_comp, IsPullback.lift_fst, (iter T k).map_comp,
        ← Category.assoc, hyp, hv0]
    · rw [Category.assoc, ← (iter T k).map_comp, IsPullback.lift_snd, (iter T k).map_id,
        Category.comp_id]
  have hy : y ≫ (iter T k).map (ℓ.app X) = u := by
    change y ≫ (iter T k).map (ℓ.app X) = u₀
    rw [hℓμ, (iter T k).map_comp, ← Category.assoc, hyj, hvμ]
  exact ⟨y, hy, fun m hm ↦ hmono (hm.trans hy.symm)⟩

/-- Typeclass instance registering non-singularity of every free lift. -/
instance instIsNonSingularFree (X : C) : ((free C).obj X).IsNonSingular :=
  isNonSingular_free X

/-- Non-singularity is preserved by the lifted tangent endofunctor `tangentEndofunctor C`. -/
theorem isNonSingular_tangentEndofunctor {E : Lift C} (hE : E.IsNonSingular) :
    ((tangentEndofunctor C).obj E).IsNonSingular := by
  let eA : T.obj E.A ≅ ((tangentEndofunctor C).obj E).A := Iso.refl (T.obj E.A)
  let eTA : T.obj (T.obj E.A) ≅ T.obj ((tangentEndofunctor C).obj E).A :=
    { hom := c.app E.A, inv := c.app E.A, hom_inv_id := c_c E.A, inv_hom_id := c_c E.A }
  have hlift : liftIdemp ((tangentEndofunctor C).obj E) = T.map (liftIdemp E) := by
    rw [liftIdemp_eq, liftIdemp_eq, ← T.map_comp, ← T.map_comp]
    apply congrArg T.map
    change (T.map E.a ≫ c.app E.A) ≫ p.app (T.obj E.A) = T.map (E.a ≫ p.app E.A)
    rw [Category.assoc, c_proj_snd, T.map_comp]
  have hcomm1 : eTA.hom ≫ liftIdemp ((tangentEndofunctor C).obj E) =
      T.map (liftIdemp E) ≫ eTA.hom := by
    change c.app E.A ≫ liftIdemp ((tangentEndofunctor C).obj E) =
      T.map (liftIdemp E) ≫ c.app E.A
    rw [hlift, liftIdemp_def]
    have hc := c.naturality (((naturalIdempotent C).app E).f)
    dsimp at hc
    exact hc.symm
  have hcomm2 : eTA.hom ≫ freeIdemp ((tangentEndofunctor C).obj E) =
      T.map (freeIdemp E) ≫ eTA.hom := by
    change c.app E.A ≫ freeIdemp ((tangentEndofunctor C).obj E) =
      T.map (freeIdemp E) ≫ c.app E.A
    rw [freeIdemp_eq, freeIdemp_eq]
    change c.app E.A ≫ p.app (T.obj E.A) ≫ zero.app (T.obj E.A) =
      T.map (p.app E.A ≫ zero.app E.A) ≫ c.app E.A
    rw [T.map_comp, ← Category.assoc, c_proj_snd, Category.assoc, map_zero_c]
  rw [isNonSingular_iff_forall_fork]
  intro k
  have hk1 : IsLimit ((iter T (k + 1)).mapCone (nonSingularFork E)) :=
    (hE.isLimit_iter (k + 1)).some
  have hkSucc : IsLimit ((iter T k).mapCone (T.mapCone (nonSingularFork E))) :=
    isLimitIterSuccEquiv (nonSingularFork E) k hk1
  have hforkEq : T.map E.a ≫ T.map (liftIdemp E) = T.map E.a ≫ T.map (freeIdemp E) := by
    simp only [← T.map_comp]
    rw [lift_fork_eq]
  let eMap : parallelPair (liftIdemp E) (freeIdemp E) ⋙ T ≅
      parallelPair (T.map (liftIdemp E)) (T.map (freeIdemp E)) :=
    parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  let eMapIter : (parallelPair (liftIdemp E) (freeIdemp E) ⋙ T) ⋙ iter T k ≅
      parallelPair (T.map (liftIdemp E)) (T.map (freeIdemp E)) ⋙ iter T k :=
    Functor.isoWhiskerRight eMap (iter T k)
  have hkFork : IsLimit (Fork.ofι ((iter T k).map (T.map E.a))
      (by simp only [← Functor.map_comp, lift_fork_eq]) :
      Fork ((iter T k).map (T.map (liftIdemp E))) ((iter T k).map (T.map (freeIdemp E)))) := by
    refine (isLimitMapConeForkEquiv (iter T k) hforkEq).toFun ?_
    refine IsLimit.equivOfNatIsoOfIso eMapIter
      ((iter T k).mapCone (T.mapCone (nonSingularFork E)))
      ((iter T k).mapCone (Fork.ofι (T.map E.a) hforkEq))
      (Cone.ext (Iso.refl _) fun j ↦ ?_) hkSucc
    cases j
    · change (iter T k).map (T.map E.a) ≫ (iter T k).map (𝟙 _) =
        𝟙 _ ≫ (iter T k).map (T.map E.a)
      rw [(iter T k).map_id, Category.comp_id, Category.id_comp]
    · change (iter T k).map (T.map (E.a ≫ liftIdemp E)) ≫ (iter T k).map (𝟙 _) =
        𝟙 _ ≫ (iter T k).map (T.map E.a ≫ T.map (liftIdemp E))
      rw [(iter T k).map_id, Category.comp_id, Category.id_comp, T.map_comp]
  refine ⟨Fork.isLimitOfIsos _ hkFork _ ((iter T k).mapIso eTA) ((iter T k).mapIso eTA)
    ((iter T k).mapIso eA) ?_ ?_ ?_⟩
  · simpa only [Functor.mapIso_hom, ← Functor.map_comp] using congrArg (iter T k).map hcomm1
  · simpa only [Functor.mapIso_hom, ← Functor.map_comp] using congrArg (iter T k).map hcomm2
  · change (iter T k).map (𝟙 _) ≫ (iter T k).map (T.map E.a ≫ c.app E.A) =
      (iter T k).map (T.map E.a) ≫ (iter T k).map (c.app E.A)
    rw [(iter T k).map_id, Category.id_comp, (iter T k).map_comp]

/-- Typeclass instance registering closure of `IsNonSingular` under `tangentEndofunctor C`. -/
instance instIsNonSingularTangentEndofunctor (E : Lift C) [hE : E.IsNonSingular] :
    ((tangentEndofunctor C).obj E).IsNonSingular :=
  isNonSingular_tangentEndofunctor hE

/-- Non-singular lifts are closed under `T`-limits in `Lift C`: for any diagram `K : J ⥤ Lift C`
of non-singular lifts and any cone `s : Cone K` whose underlying cone `(forget C).mapCone s` is
a limit cone preserved by every `iter T k`, the cone point `s.pt` is non-singular. -/
theorem isNonSingular_isLimit {J : Type w} [Category.{w'} J] {K : J ⥤ Lift C}
    (hK : ∀ j : J, (K.obj j).IsNonSingular) (s : Cone K)
    (hs : ∀ k : ℕ, Nonempty (IsLimit ((iter T k).mapCone ((forget C).mapCone s)))) :
    s.pt.IsNonSingular := by
  refine IsNonSingular.mk_of_existsUnique fun k {W} u hu ↦ ?_
  have hlimk : IsLimit ((iter T k).mapCone ((forget C).mapCone s)) := (hs k).some
  have hlimk1 : IsLimit ((iter T k).mapCone (T.mapCone ((forget C).mapCone s))) :=
    isLimitIterSuccEquiv ((forget C).mapCone s) k (hs (k + 1)).some
  have huj : ∀ j : J,
      (u ≫ (iter T k).map (T.map (s.π.app j).f)) ≫ (iter T k).map (liftIdemp (K.obj j)) =
        (u ≫ (iter T k).map (T.map (s.π.app j).f)) ≫ (iter T k).map (freeIdemp (K.obj j)) := by
    intro j
    let πj : s.pt ⟶ K.obj j := s.π.app j
    have hl := congrArg (· ≫ (iter T k).map (T.map πj.f)) hu
    simp only [Category.assoc, ← (iter T k).map_comp] at hl
    rw [← naturalIdempotent_map_free_eq πj, ← freeIdemp_naturality πj] at hl
    simpa only [(iter T k).map_comp, ← Category.assoc] using hl
  let lCone : Cone ((K ⋙ forget C) ⋙ iter T k) :=
    { pt := W
      π :=
        { app := fun j ↦ ((isNonSingular_iff_existsUnique (K.obj j)).mp (hK j) k
            (u ≫ (iter T k).map (T.map (s.π.app j).f)) (huj j)).choose
          naturality := fun {j j'} f ↦ by
            have hl := ((isNonSingular_iff_existsUnique (K.obj j)).mp (hK j) k
              (u ≫ (iter T k).map (T.map (s.π.app j).f)) (huj j)).choose_spec.1
            have hl' := ((isNonSingular_iff_existsUnique (K.obj j')).mp (hK j') k
              (u ≫ (iter T k).map (T.map (s.π.app j').f)) (huj j')).choose_spec.1
            have hmono := @isMono_iter_lift_of_isNonSingular C _ _ (K.obj j') (hK j') k
            dsimp at hl hl' ⊢
            rw [Category.id_comp, ← cancel_mono ((iter T k).map (K.obj j').a), Category.assoc,
              ← (iter T k).map_comp, ← hom_h (K.map f), (iter T k).map_comp, ← Category.assoc,
              hl, hl', Category.assoc, ← (iter T k).map_comp, ← T.map_comp]
            have hw := congrArg WeakComonad.Coalgebra.Hom.f (s.w f)
            dsimp at hw
            rw [hw] } }
  let l : W ⟶ (iter T k).obj s.pt.A := hlimk.lift lCone
  have hl_fac : ∀ j : J, l ≫ (iter T k).map (s.π.app j).f = lCone.π.app j := fun j ↦
    hlimk.fac lCone j
  have hl_eq : l ≫ (iter T k).map s.pt.a = u := by
    apply hlimk1.hom_ext
    intro j
    let πj : s.pt ⟶ K.obj j := s.π.app j
    have hlj := ((isNonSingular_iff_existsUnique (K.obj j)).mp (hK j) k
      (u ≫ (iter T k).map (T.map πj.f)) (huj j)).choose_spec.1
    dsimp at hlj ⊢
    rw [Category.assoc, ← (iter T k).map_comp, hom_h πj, (iter T k).map_comp, ← Category.assoc]
    have hfacj : l ≫ (iter T k).map πj.f = lCone.π.app j := hl_fac j
    rw [hfacj, hlj]
  refine ⟨l, hl_eq, fun m hm ↦ ?_⟩
  apply hlimk.hom_ext
  intro j
  let πj : s.pt ⟶ K.obj j := s.π.app j
  have hj_uniq := ((isNonSingular_iff_existsUnique (K.obj j)).mp (hK j) k
    (u ≫ (iter T k).map (T.map πj.f)) (huj j)).choose_spec.2
  have hfacj : l ≫ (iter T k).map πj.f = lCone.π.app j := hl_fac j
  dsimp at hfacj ⊢
  rw [hfacj]
  apply hj_uniq
  change (m ≫ (iter T k).map πj.f) ≫ (iter T k).map (K.obj j).a =
    u ≫ (iter T k).map (T.map πj.f)
  rw [Category.assoc, ← (iter T k).map_comp, ← hom_h πj, (iter T k).map_comp, ← Category.assoc,
    hm]

/-- Non-singularity is preserved by `Lift.liftCone` when the underlying limit cone in `C` is
preserved by every `iter T k`. -/
theorem isNonSingular_liftCone {J : Type w} [Category.{w'} J] {K : J ⥤ Lift C}
    (hK : ∀ j : J, (K.obj j).IsNonSingular) (c : Cone (K ⋙ forget C))
    (hsT : IsLimit (T.mapCone c)) (hsTT : IsLimit ((T ⋙ T).mapCone c))
    (hc : ∀ k : ℕ, Nonempty (IsLimit ((iter T k).mapCone c))) :
    (liftCone K c hsT hsTT).pt.IsNonSingular :=
  isNonSingular_isLimit hK _ (by simpa only [forget_mapCone_liftCone] using hc)

/-- Non-singular lifts are closed under `T`-equalizers in `Lift C`. -/
theorem isNonSingular_isEqualizer {E F : Lift C} {φ ψ : E ⟶ F} [hE : E.IsNonSingular]
    [hF : F.IsNonSingular] (s : Fork φ ψ)
    (hs : ∀ k : ℕ, Nonempty (IsLimit ((iter T k).mapCone ((forget C).mapCone s)))) :
    s.pt.IsNonSingular :=
  isNonSingular_isLimit (fun | .zero => hE | .one => hF) s hs

/-- Non-singular lifts are closed under `T`-binary products in `Lift C`. -/
theorem isNonSingular_isBinaryProduct {E F : Lift C} [hE : E.IsNonSingular] [hF : F.IsNonSingular]
    (s : BinaryFan E F)
    (hs : ∀ k : ℕ, Nonempty (IsLimit ((iter T k).mapCone ((forget C).mapCone s)))) :
    s.pt.IsNonSingular :=
  isNonSingular_isLimit (fun | ⟨.left⟩ => hE | ⟨.right⟩ => hF) s hs

/-- Any `T`-terminal object in `Lift C` is non-singular. -/
theorem isNonSingular_isTerminal (s : Cone (Functor.empty.{0} (Lift C)))
    (hs : ∀ k : ℕ, Nonempty (IsLimit ((iter T k).mapCone ((forget C).mapCone s)))) :
    s.pt.IsNonSingular :=
  isNonSingular_isLimit (fun j ↦ j.as.elim) s hs

end ClosureProperties

end CategoryTheory.TangentCategory.Lift
