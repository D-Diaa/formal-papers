module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.Data.Nat.Prime.Factorial
import TauCeti.Algebra.Category.CommAlgCat.FilteredColimits

/-!
# Limit-Preserving Moduli Functors and Filtered Approximation

Artin's first global representability axiom (Axiom `[1]`) requires a moduli functor over a base
ring or scheme to be *limit preserving* (*locally of finite presentation*): sections over a
filtered colimit of commutative algebras, or dually over a cofiltered limit of affine (or
quasi-compact quasi-separated with affine transitions) schemes, descend to a finite stage and are
determined up to finite-stage refinement.

## Main declarations

- `CommAlgCat`: `IsLimitPreserving`, `isLimitPreserving_iff`,
  `isLimitPreserving_iff_forall_isColimit`, `IsLimitPreserving.of_iso`, `isLimitPreserving_congr`,
  `instIsLimitPreservingConstPUnit`, `instIsLimitPreservingTerminal`,
  `instIsLimitPreservingCoyoneda`, `isLimitPreserving_limit`, `instIsLimitPreservingProd`,
  `instIsLimitPreservingPiObj`, `instIsLimitPreservingPullback`, `instIsLimitPreservingEqualizer`,
  `affineLineFunctor`, `unitsFunctor`, `natTupleFunctor`, `instIsLimitPreservingAffineLineFunctor`,
  `instIsLimitPreservingUnitsFunctor`, `mvPolyFinDiagram`, `mvPolyNatCocone`,
  `mvPolyNatCoconeIsColimit`, `not_isLimitPreserving_natTupleFunctor`.
- `AlgebraicGeometry`: `IsQcqsTowerLimitPreserving`, `IsAffineTowerLimitPreserving`,
  `IsQcqsTowerLimitPreserving.toIsAffineTowerLimitPreserving`,
  `isQcqsTowerLimitPreserving_iff_forall_isLimit`,
  `isAffineTowerLimitPreserving_iff_forall_isLimit`, `instIsQcqsTowerLimitPreservingYoneda`,
  `instIsAffineTowerLimitPreservingYoneda`, `factorialLocalizationDiagram`,
  `specFactorialOverTower`, `specFactorialOverCone`, `specFactorialOverConeIsLimit`,
  `not_isAffineTowerLimitPreserving_yoneda_spec_rat_int`,
  `not_locallyOfFinitePresentation_spec_rat_int`.
- `TauCeti.AlgebraicGeometry.Spaces`: `IsLimitPreservingPresheaf`,
  `isLimitPreservingPresheaf_iff_forall_isLimit`, `isLimitPreservingPresheaf_of_presheaf`,
  `isLimitPreservingPresheaf_yoneda_of_isTerminal`,
  `isLimitPreservingPresheaf_yoneda_of_specULiftZ`,
  `not_isLimitPreservingPresheaf_yoneda_spec_rat`.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Polynomial

universe u v

private lemma preservesColimit_iff_cocone {C : Type*} [Category* C] {J : Type u}
    [SmallCategory J] [IsFiltered J] (D : J ⥤ C) (F : C ⥤ Type v) :
    PreservesColimit D F ↔ ∀ (c : Cocone D), IsColimit c →
      (∀ ξ : F.obj c.pt, ∃ (j : J) (ξj : F.obj (D.obj j)), F.map (c.ι.app j) ξj = ξ) ∧
      (∀ {i j : J} (ξi : F.obj (D.obj i)) (ξj : F.obj (D.obj j)),
        F.map (c.ι.app i) ξi = F.map (c.ι.app j) ξj →
          ∃ (k : J) (u : i ⟶ k) (v : j ⟶ k), F.map (D.map u) ξi = F.map (D.map v) ξj) := by
  refine ⟨fun _ c hc ↦ ?_, fun H ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  · have hcF : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
    exact ⟨fun ξ ↦ Types.jointly_surjective_of_isColimit hcF ξ,
      fun _ _ hξ ↦ (Types.FilteredColimit.isColimit_eq_iff (D ⋙ F) hcF).mp hξ⟩
  · obtain ⟨hsurj, hinj⟩ := H c hc
    exact Types.FilteredColimit.isColimitOf (D ⋙ F) (F.mapCocone c)
      (fun ξ ↦ let ⟨j, ξj, h⟩ := hsurj ξ; ⟨j, ξj, h.symm⟩)
      (fun _ _ ξi ξj hξ ↦ hinj ξi ξj hξ)

private lemma preservesColimit_op_iff_cone {C : Type*} [Category* C] {I : Type u}
    [SmallCategory I] [IsCofiltered I] (D : I ⥤ C) (F : Cᵒᵖ ⥤ Type v) :
    PreservesColimit D.op F ↔ ∀ (c : Cone D), IsLimit c →
      (∀ ξ : F.obj (op c.pt), ∃ (i : I) (ξi : F.obj (op (D.obj i))),
        F.map (c.π.app i).op ξi = ξ) ∧
      (∀ {i j : I} (ξi : F.obj (op (D.obj i))) (ξj : F.obj (op (D.obj j))),
        F.map (c.π.app i).op ξi = F.map (c.π.app j).op ξj →
          ∃ (k : I) (u : k ⟶ i) (v : k ⟶ j), F.map (D.map u).op ξi = F.map (D.map v).op ξj) := by
  rw [preservesColimit_iff_cocone D.op F]
  refine ⟨fun H c hc ↦ ?_, fun H c hc ↦ ?_⟩
  · obtain ⟨hs, hi⟩ := H c.op hc.op
    exact ⟨fun ξ ↦ let ⟨j, ξj, h⟩ := hs ξ; ⟨j.unop, ξj, h⟩,
      fun ξi ξj hξ ↦ let ⟨k, u, v, h⟩ := hi ξi ξj hξ; ⟨k.unop, u.unop, v.unop, h⟩⟩
  · obtain ⟨hs, hi⟩ := H c.unop hc.unop
    exact ⟨fun ξ ↦ let ⟨i, ξi, h⟩ := hs ξ; ⟨op i, ξi, h⟩,
      fun ξi ξj hξ ↦ let ⟨k, u, v, h⟩ := hi ξi ξj hξ; ⟨op k, u.op, v.op, h⟩⟩

namespace CommAlgCat
section FilteredCharacterization
variable {R : Type u} [CommRing R]

/-- A covariant functor `F : CommAlgCat.{u} R ⥤ Type v` is *limit preserving* (or *finitely
presented in the sense of Artin*) if it preserves `u`-small filtered colimits. -/
class IsLimitPreserving (F : CommAlgCat.{u} R ⥤ Type v) : Prop where
  /-- Preservation of `u`-small filtered colimits by `F`. -/
  preservesFilteredColimits : PreservesFilteredColimitsOfSize.{u, u} F

attribute [instance] IsLimitPreserving.preservesFilteredColimits

/-- A functor `F : CommAlgCat.{u} R ⥤ Type v` is limit preserving iff it preserves `u`-small
filtered colimits. -/
@[simp, grind =] theorem isLimitPreserving_iff (F : CommAlgCat.{u} R ⥤ Type v) :
    IsLimitPreserving F ↔ PreservesFilteredColimitsOfSize.{u, u} F :=
  ⟨fun h ↦ h.preservesFilteredColimits, fun h ↦ ⟨h⟩⟩

/-- When the target universe is `u`, `IsLimitPreserving F` equals `PreservesFilteredColimits F`. -/
theorem isLimitPreserving_iff_preservesFilteredColimits (F : CommAlgCat.{u} R ⥤ Type u) :
    IsLimitPreserving F ↔ PreservesFilteredColimits F := isLimitPreserving_iff F

/-- Every limit-preserving functor on `CommAlgCat.{u} R` preserves `0`-small filtered colimits. -/
theorem IsLimitPreserving.preservesSmallestFilteredColimits (F : CommAlgCat.{u} R ⥤ Type v)
    [IsLimitPreserving F] : PreservesFilteredColimitsOfSize.{0, 0} F :=
  preservesSmallestFilteredColimits_of_preservesFilteredColimits F

/-- Concrete two-part Artin characterization of limit-preserving functors on `CommAlgCat.{u} R`:
`F` preserves filtered colimits iff for every `u`-small filtered diagram `D : J ⥤ CommAlgCat.{u} R`
and colimit cocone `c`, `F` satisfies stage surjectivity and finite-stage germinal injectivity. -/
theorem isLimitPreserving_iff_forall_isColimit (F : CommAlgCat.{u} R ⥤ Type v) :
    IsLimitPreserving F ↔
      ∀ {J : Type u} [SmallCategory J] [IsFiltered J] (D : J ⥤ CommAlgCat.{u} R)
        (c : Cocone D), IsColimit c →
          (∀ ξ : F.obj c.pt, ∃ (j : J) (ξj : F.obj (D.obj j)), F.map (c.ι.app j) ξj = ξ) ∧
          (∀ {i j : J} (ξi : F.obj (D.obj i)) (ξj : F.obj (D.obj j)),
            F.map (c.ι.app i) ξi = F.map (c.ι.app j) ξj →
              ∃ (k : J) (u : i ⟶ k) (v : j ⟶ k), F.map (D.map u) ξi = F.map (D.map v) ξj) :=
  ⟨fun _ _ _ _ D ↦ (preservesColimit_iff_cocone D F).mp inferInstance,
    fun H ↦ ⟨⟨fun _ _ _ ↦ ⟨fun {D} ↦ (preservesColimit_iff_cocone D F).mpr (H D)⟩⟩⟩⟩

/-- Stage surjectivity of a limit-preserving algebra functor along any filtered colimit cocone. -/
theorem IsLimitPreserving.exists_stage_of_isColimit {F : CommAlgCat.{u} R ⥤ Type v}
    [hF : IsLimitPreserving F] {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ CommAlgCat.{u} R} {c : Cocone D} (hc : IsColimit c) (ξ : F.obj c.pt) :
    ∃ (j : J) (ξj : F.obj (D.obj j)), F.map (c.ι.app j) ξj = ξ :=
  ((isLimitPreserving_iff_forall_isColimit F).mp hF D c hc).1 ξ

/-- Germinal injectivity of a limit-preserving algebra functor along any filtered colimit cocone. -/
theorem IsLimitPreserving.exists_eq_of_map_eq_of_isColimit {F : CommAlgCat.{u} R ⥤ Type v}
    [hF : IsLimitPreserving F] {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ CommAlgCat.{u} R} {c : Cocone D} (hc : IsColimit c) {i j : J}
    {ξi : F.obj (D.obj i)} {ξj : F.obj (D.obj j)}
    (hξ : F.map (c.ι.app i) ξi = F.map (c.ι.app j) ξj) :
    ∃ (k : J) (u : i ⟶ k) (v : j ⟶ k), F.map (D.map u) ξi = F.map (D.map v) ξj :=
  ((isLimitPreserving_iff_forall_isColimit F).mp hF D c hc).2 ξi ξj hξ

/-- Limit preservation is invariant under natural isomorphism of functors. -/
theorem IsLimitPreserving.of_iso {F G : CommAlgCat.{u} R ⥤ Type v} [IsLimitPreserving F]
    (e : F ≅ G) : IsLimitPreserving G := ⟨⟨fun _ _ _ ↦ preservesColimitsOfShape_of_natIso e⟩⟩

/-- Two naturally isomorphic functors on `CommAlgCat.{u} R` are simultaneously limit preserving. -/
theorem isLimitPreserving_congr {F G : CommAlgCat.{u} R ⥤ Type v} (e : F ≅ G) :
    IsLimitPreserving F ↔ IsLimitPreserving G :=
  ⟨fun _ ↦ IsLimitPreserving.of_iso e, fun _ ↦ IsLimitPreserving.of_iso e.symm⟩

/-- The constant singleton functor `Functor.const _ PUnit` on `CommAlgCat.{u} R` is limit
preserving. -/
instance instIsLimitPreservingConstPUnit :
    IsLimitPreserving ((Functor.const (CommAlgCat.{u} R)).obj PUnit.{v + 1}) where
  preservesFilteredColimits :=
    ⟨fun _ _ _ ↦ ⟨fun {_} ↦ ⟨fun {_} _ ↦ ⟨Types.FilteredColimit.isColimitOf' _ _
      (fun ⟨⟩ ↦ ⟨IsFiltered.nonempty.some, PUnit.unit, rfl⟩)
      (fun i ⟨⟩ ⟨⟩ _ ↦ ⟨i, 𝟙 i, rfl⟩)⟩⟩⟩⟩

/-- For any finitely presented `R`-algebra `B : CommAlgCat.{u} R`, `coyoneda.obj (op B)` is limit
preserving. -/
instance instIsLimitPreservingCoyoneda (B : CommAlgCat.{u} R) [Algebra.FinitePresentation R B] :
    IsLimitPreserving (coyoneda.obj (op B)) := by
  refine ⟨⟨fun _ _ _ ↦ ?_⟩⟩
  let E := commAlgCatEquivUnder (CommRingCat.of R)
  have hS : (E.functor.obj B).hom.hom.FinitePresentation :=
    (RingHom.finitePresentation_algebraMap (A := R) (B := B)).mpr inferInstance
  have _ : PreservesFilteredColimits (coyoneda.obj (op (E.functor.obj B))) :=
    CommRingCat.preservesFilteredColimits_coyoneda (CommRingCat.of R) (E.functor.obj B) hS
  let heq : coyoneda.obj (op B) ≅ E.functor ⋙ coyoneda.obj (op (E.functor.obj B)) :=
    NatIso.ofComponents (fun _ ↦ E.fullyFaithfulFunctor.homEquiv.toIso)
      (fun f ↦ by ext g; exact E.functor.map_comp g f)
  exact preservesColimitsOfShape_of_natIso heq.symm
end FilteredCharacterization

section FiniteLimitClosure
variable {R : Type u} [CommRing R]

/-- Limit-preserving functors in `CommAlgCat.{u} R ⥤ Type u` are closed under finite limits. -/
theorem isLimitPreserving_limit {I : Type} [SmallCategory I] [FinCategory I]
    (L : I ⥤ CommAlgCat.{u} R ⥤ Type u) [∀ i, IsLimitPreserving (L.obj i)] :
    IsLimitPreserving (limit L) := by
  refine ⟨⟨fun J _ _ ↦ ?_⟩⟩
  have _ : PreservesColimitsOfShape J L.flip :=
    preservesColimitsOfShape_of_evaluation L.flip J fun i ↦
      preservesColimitsOfShape_of_natIso (Iso.refl (L.obj i))
  have _ : PreservesColimitsOfShape J (lim : (I ⥤ Type u) ⥤ Type u) :=
    (preservesColimitsOfShape_lim_iff_preservesLimitsOfShape_colim I J (Type u)).mpr inferInstance
  exact preservesColimitsOfShape_of_natIso (F := L.flip ⋙ lim) (G := limit L)
    ((lim.isLimitCone L).conePointUniqueUpToIso (limit.isLimit L))

/-- The terminal functor `⊤_ (CommAlgCat.{u} R ⥤ Type u)` is limit preserving. -/
instance instIsLimitPreservingTerminal : IsLimitPreserving (⊤_ (CommAlgCat.{u} R ⥤ Type u)) :=
  have _ : ∀ i : Discrete PEmpty.{1},
      IsLimitPreserving ((Functor.empty (CommAlgCat.{u} R ⥤ Type u)).obj i) := fun ⟨i⟩ ↦ i.elim
  isLimitPreserving_limit (Functor.empty (CommAlgCat.{u} R ⥤ Type u))

/-- Limit-preserving functors in `CommAlgCat.{u} R ⥤ Type u` are closed under binary products. -/
instance instIsLimitPreservingProd (F G : CommAlgCat.{u} R ⥤ Type u)
    [IsLimitPreserving F] [IsLimitPreserving G] : IsLimitPreserving (F ⨯ G) := by
  have _ : ∀ p : Discrete WalkingPair, IsLimitPreserving ((pair F G).obj p) := by
    rintro ⟨_ | _⟩ <;> dsimp <;> infer_instance
  exact isLimitPreserving_limit (pair F G)

/-- Limit-preserving functors in `CommAlgCat.{u} R ⥤ Type u` are closed under finite products. -/
instance instIsLimitPreservingPiObj {ι : Type} [Finite ι]
    (F : ι → (CommAlgCat.{u} R ⥤ Type u)) [∀ i, IsLimitPreserving (F i)] :
    IsLimitPreserving (∏ᶜ F) := by
  classical
  cases nonempty_fintype ι
  have _ : ∀ i : Discrete ι, IsLimitPreserving ((Discrete.functor F).obj i) :=
    fun ⟨i⟩ ↦ inferInstanceAs (IsLimitPreserving (F i))
  exact isLimitPreserving_limit (Discrete.functor F)

/-- Limit-preserving functors in `CommAlgCat.{u} R ⥤ Type u` are closed under pullbacks. -/
instance instIsLimitPreservingPullback {F G H : CommAlgCat.{u} R ⥤ Type u} (α : F ⟶ H) (β : G ⟶ H)
    [IsLimitPreserving F] [IsLimitPreserving G] [IsLimitPreserving H] :
    IsLimitPreserving (Limits.pullback α β) := by
  have _ : ∀ p : WalkingCospan, IsLimitPreserving ((cospan α β).obj p) := by
    rintro (_ | _ | _)
    · exact inferInstanceAs (IsLimitPreserving H)
    · exact inferInstanceAs (IsLimitPreserving F)
    · exact inferInstanceAs (IsLimitPreserving G)
  exact isLimitPreserving_limit (cospan α β)

/-- Limit-preserving functors in `CommAlgCat.{u} R ⥤ Type u` are closed under equalizers. -/
instance instIsLimitPreservingEqualizer {F G : CommAlgCat.{u} R ⥤ Type u} (α β : F ⟶ G)
    [IsLimitPreserving F] [IsLimitPreserving G] : IsLimitPreserving (Limits.equalizer α β) := by
  have _ : ∀ p : WalkingParallelPair, IsLimitPreserving ((parallelPair α β).obj p) := by
    rintro (_ | _)
    · exact inferInstanceAs (IsLimitPreserving F)
    · exact inferInstanceAs (IsLimitPreserving G)
  exact isLimitPreserving_limit (parallelPair α β)
end FiniteLimitClosure

section AlgebraWitnesses
variable (R : Type u) [CommRing R]

/-- The affine-line functor `A ↦ A` on `CommAlgCat.{u} R` (the underlying-set functor). -/
def affineLineFunctor : CommAlgCat.{u} R ⥤ Type u := forget (CommAlgCat.{u} R)

/-- Explicit definition of `affineLineFunctor`. -/
theorem affineLineFunctor_def : affineLineFunctor R = forget (CommAlgCat.{u} R) := rfl

/-- On objects, `affineLineFunctor R` sends an `R`-algebra `A` to its underlying carrier. -/
@[simp, grind =] theorem affineLineFunctor_obj (A : CommAlgCat.{u} R) :
    (affineLineFunctor R).obj A = A := rfl

/-- On morphisms, `affineLineFunctor R` acts by applying the `R`-algebra homomorphism. -/
@[grind =] theorem affineLineFunctor_map_apply {A B : CommAlgCat.{u} R} (f : A ⟶ B) (a : A) :
    (affineLineFunctor R).map f a = f a := rfl

/-- Natural isomorphism between `Hom_R(R[X], -)` and `affineLineFunctor R`. -/
noncomputable def coyonedaPolynomialIsoAffineLineFunctor :
    coyoneda.obj (op (CommAlgCat.of R R[X])) ≅ affineLineFunctor R :=
  NatIso.ofComponents
    (fun A ↦
      { hom := TypeCat.ofHom fun φ ↦ φ.hom Polynomial.X
        inv := TypeCat.ofHom fun a : A ↦ CommAlgCat.ofHom (Polynomial.aeval a)
        hom_inv_id := by
          ext φ; exact CommAlgCat.hom_ext (Polynomial.algHom_ext (Polynomial.aeval_X _))
        inv_hom_id := by ext (a : A); exact Polynomial.aeval_X a })
    (fun _ ↦ rfl)

/-- The forward direction of `coyonedaPolynomialIsoAffineLineFunctor R` evaluates a morphism
`R[X] ⟶ A` at `Polynomial.X`. -/
@[grind =] theorem coyonedaPolynomialIsoAffineLineFunctor_hom_app_apply
    (A : CommAlgCat.{u} R) (φ : CommAlgCat.of R R[X] ⟶ A) :
    (coyonedaPolynomialIsoAffineLineFunctor R).hom.app A φ = φ.hom Polynomial.X := rfl

/-- The inverse direction of `coyonedaPolynomialIsoAffineLineFunctor R` sends `a : A` to
evaluation `Polynomial.aeval a`. -/
@[grind =] theorem coyonedaPolynomialIsoAffineLineFunctor_inv_app_apply
    (A : CommAlgCat.{u} R) (a : A) :
    (coyonedaPolynomialIsoAffineLineFunctor R).inv.app A a =
      CommAlgCat.ofHom (Polynomial.aeval a) := rfl

/-- The affine-line functor `A ↦ A` is limit preserving over every commutative ring `R`. -/
instance instIsLimitPreservingAffineLineFunctor : IsLimitPreserving (affineLineFunctor R) where
  preservesFilteredColimits := forget_preservesFilteredColimits

/-- Over a nontrivial base ring `R`, `affineLineFunctor R` is nontrivial on `R`. -/
theorem nontrivial_affineLineFunctor_obj_self [Nontrivial R] :
    Nontrivial ((affineLineFunctor R).obj (CommAlgCat.of R R)) := inferInstanceAs (Nontrivial R)

/-- The multiplicative units functor `A ↦ Aˣ` (`\mathbb{G}_m`) on `CommAlgCat.{u} R`. -/
def unitsFunctor : CommAlgCat.{u} R ⥤ Type u where
  obj A := Aˣ
  map f := TypeCat.ofHom (Units.map (f.hom.toRingHom : _ →* _))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Explicit object formula for `unitsFunctor`. -/
@[simp, grind =]
theorem unitsFunctor_obj (A : CommAlgCat.{u} R) : (unitsFunctor R).obj A = Aˣ := rfl

/-- On morphisms, `unitsFunctor R` acts by `Units.map` along the underlying ring homomorphism. -/
@[grind =] theorem unitsFunctor_map_apply {A B : CommAlgCat.{u} R} (f : A ⟶ B) (u : Aˣ) :
    (unitsFunctor R).map f u = Units.map (f.hom.toRingHom : A →* B) u := rfl

/-- Corepresentability bijection `(R[X, X⁻¹] ⟶ A) ≃ Aˣ` for `unitsFunctor R`. -/
noncomputable def localizationAwayXHomEquivUnits (A : CommAlgCat.{u} R) :
    (CommAlgCat.of R (Localization.Away (Polynomial.X : R[X])) ⟶ A) ≃ Aˣ where
  toFun φ := Units.map (φ.hom.toRingHom : Localization.Away (Polynomial.X : R[X]) →* A)
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Polynomial.X : R[X]))
      (Polynomial.X : R[X])).unit
  invFun u := CommAlgCat.ofHom <| IsLocalization.Away.liftAlgHom (Polynomial.X : R[X])
    (f := Polynomial.aeval (u : A)) (by rw [Polynomial.aeval_X]; exact u.isUnit)
  left_inv φ := by
    refine CommAlgCat.hom_ext
      (IsLocalization.algHom_ext (Submonoid.powers (Polynomial.X : R[X]))
        (Polynomial.algHom_ext ?_))
    let uφ : Aˣ := Units.map (φ.hom.toRingHom : Localization.Away (Polynomial.X : R[X]) →* A)
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Polynomial.X : R[X]))
        (Polynomial.X : R[X])).unit
    have hu : IsUnit ((Polynomial.aeval (R := R) (uφ : A)).toRingHom Polynomial.X) := by
      change IsUnit (Polynomial.aeval (R := R) (uφ : A) Polynomial.X)
      rw [Polynomial.aeval_X]; exact uφ.isUnit
    change IsLocalization.Away.lift (Polynomial.X : R[X])
      (g := (Polynomial.aeval (R := R) (uφ : A)).toRingHom) hu
      (algebraMap R[X] (Localization.Away (Polynomial.X : R[X])) Polynomial.X) =
      φ.hom (algebraMap R[X] (Localization.Away (Polynomial.X : R[X])) Polynomial.X)
    rw [IsLocalization.Away.lift_eq]; exact Polynomial.aeval_X (uφ : A)
  right_inv u := by
    apply Units.ext
    have hu : IsUnit ((Polynomial.aeval (R := R) (u : A)).toRingHom Polynomial.X) := by
      change IsUnit (Polynomial.aeval (R := R) (u : A) Polynomial.X)
      rw [Polynomial.aeval_X]; exact u.isUnit
    change IsLocalization.Away.lift (Polynomial.X : R[X])
      (g := (Polynomial.aeval (R := R) (u : A)).toRingHom) hu
      (algebraMap R[X] (Localization.Away (Polynomial.X : R[X])) Polynomial.X) = (u : A)
    rw [IsLocalization.Away.lift_eq]; exact Polynomial.aeval_X (u : A)

/-- The underlying element of `localizationAwayXHomEquivUnits R A φ` is the image of `X` in
`Localization.Away X` under `φ`. -/
@[simp, grind =] theorem localizationAwayXHomEquivUnits_apply_val (A : CommAlgCat.{u} R)
    (φ : CommAlgCat.of R (Localization.Away (Polynomial.X : R[X])) ⟶ A) :
    ((localizationAwayXHomEquivUnits R A φ : Aˣ) : A) =
      φ (algebraMap R[X] (Localization.Away (Polynomial.X : R[X])) Polynomial.X) := rfl

/-- The inverse `(localizationAwayXHomEquivUnits R A).symm u` sends `X` in `Localization.Away X`
to `u`. -/
@[simp, grind =] theorem localizationAwayXHomEquivUnits_symm_apply_algebraMap_X
    (A : CommAlgCat.{u} R) (u : Aˣ) :
    ((localizationAwayXHomEquivUnits R A).symm u)
      (algebraMap R[X] (Localization.Away (Polynomial.X : R[X])) Polynomial.X) = (u : A) := by
  have h := (localizationAwayXHomEquivUnits R A).apply_symm_apply u
  exact (localizationAwayXHomEquivUnits_apply_val R A _).symm.trans (congrArg Units.val h)

/-- Natural isomorphism between `Hom_R(R[X, X⁻¹], -)` and `unitsFunctor R`. -/
noncomputable def coyonedaLocalizationAwayXIsoUnitsFunctor :
    coyoneda.obj (op (CommAlgCat.of R (Localization.Away (Polynomial.X : R[X])))) ≅
      unitsFunctor R :=
  NatIso.ofComponents (fun A ↦ (localizationAwayXHomEquivUnits R A).toIso)
    (fun _ ↦ by ext; exact Units.ext rfl)

/-- Componentwise evaluation of the forward direction of
`coyonedaLocalizationAwayXIsoUnitsFunctor R`. -/
@[grind =] theorem coyonedaLocalizationAwayXIsoUnitsFunctor_hom_app_apply
    (A : CommAlgCat.{u} R)
    (φ : CommAlgCat.of R (Localization.Away (Polynomial.X : R[X])) ⟶ A) :
    (coyonedaLocalizationAwayXIsoUnitsFunctor R).hom.app A φ =
      localizationAwayXHomEquivUnits R A φ := rfl

/-- Componentwise evaluation of the inverse direction of
`coyonedaLocalizationAwayXIsoUnitsFunctor R`. -/
@[grind =] theorem coyonedaLocalizationAwayXIsoUnitsFunctor_inv_app_apply
    (A : CommAlgCat.{u} R) (u : Aˣ) :
    (coyonedaLocalizationAwayXIsoUnitsFunctor R).inv.app A u =
      (localizationAwayXHomEquivUnits R A).symm u := rfl

/-- The multiplicative units functor `A ↦ Aˣ` is limit preserving over any commutative ring `R`. -/
instance instIsLimitPreservingUnitsFunctor : IsLimitPreserving (unitsFunctor R) := by
  have _ : Algebra.FinitePresentation R[X] (Localization.Away (Polynomial.X : R[X])) :=
    IsLocalization.Away.finitePresentation (Polynomial.X : R[X])
  have _ : Algebra.FinitePresentation R (Localization.Away (Polynomial.X : R[X])) :=
    Algebra.FinitePresentation.trans R R[X] (Localization.Away (Polynomial.X : R[X]))
  exact IsLimitPreserving.of_iso (coyonedaLocalizationAwayXIsoUnitsFunctor R)

/-- Over a nontrivial ring `R`, `unitsFunctor R` distinguishes `1` and `X` over `R[X, X⁻¹]`. -/
theorem nontrivial_unitsFunctor_obj_laurent [Nontrivial R] :
    Nontrivial
      ((unitsFunctor R).obj (CommAlgCat.of R (Localization.Away (Polynomial.X : R[X])))) := by
  change Nontrivial (Localization.Away (Polynomial.X : R[X]))ˣ
  refine ⟨⟨1, (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (Polynomial.X : R[X])) (Polynomial.X : R[X])).unit, fun h ↦ ?_⟩⟩
  have hval : algebraMap R[X] (Localization.Away (Polynomial.X : R[X])) 1 =
      algebraMap R[X] (Localization.Away (Polynomial.X : R[X])) Polynomial.X := by
    rw [map_one]; exact congrArg Units.val h
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (Polynomial.X : R[X]))
    (Localization.Away (Polynomial.X : R[X]))).mp hval
  have hc := congrArg (fun p : R[X] ↦ p.coeff k) hk; simp [← pow_succ] at hc

/-- The countable-tuple functor `A ↦ (ℕ → A)` (`\mathrm{Hom}_R(R[T_0, T_1, \dots], -)`) on
`CommAlgCat.{u} R`. -/
def natTupleFunctor : CommAlgCat.{u} R ⥤ Type u where
  obj A := ℕ → A
  map f := TypeCat.ofHom fun s m ↦ f (s m)

/-- Explicit object formula for `natTupleFunctor`. -/
@[simp, grind =] theorem natTupleFunctor_obj (A : CommAlgCat.{u} R) :
    (natTupleFunctor R).obj A = (ℕ → A) := rfl

/-- On morphisms, `natTupleFunctor R` acts coordinatewise by applying `f`. -/
@[grind =] theorem natTupleFunctor_map_apply {A B : CommAlgCat.{u} R} (f : A ⟶ B)
    (s : ℕ → A) (m : ℕ) : (natTupleFunctor R).map f s m = f (s m) := rfl

/-- Directed `u`-small diagram `n ↦ MvPolynomial (Fin n.down) R` in `CommAlgCat.{u} R`. -/
noncomputable def mvPolyFinDiagram : ULift.{u} ℕ ⥤ CommAlgCat.{u} R where
  obj n := CommAlgCat.of R (MvPolynomial (Fin n.down) R)
  map f := CommAlgCat.ofHom (MvPolynomial.rename (Fin.castLE (ULift.down_le.mpr (leOfHom f))))
  map_id _ := CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i ↦ by simp)
  map_comp _ _ := CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i ↦ by simp)

/-- The `n`-th object of `mvPolyFinDiagram R` is `MvPolynomial (Fin n.down) R`. -/
@[simp, grind =] theorem mvPolyFinDiagram_obj (n : ULift.{u} ℕ) :
    (mvPolyFinDiagram R).obj n = CommAlgCat.of R (MvPolynomial (Fin n.down) R) := rfl

/-- Canonical colimit cocone exhibiting `MvPolynomial ℕ R` as `colim_n MvPolynomial (Fin n) R`. -/
noncomputable def mvPolyNatCocone : Cocone (mvPolyFinDiagram R) where
  pt := CommAlgCat.of R (MvPolynomial ℕ R)
  ι := { app n := CommAlgCat.ofHom (MvPolynomial.rename fun i : Fin n.down ↦ (i : ℕ))
         naturality _ _ _ :=
           CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i ↦ by simp [mvPolyFinDiagram]) }

/-- The cocone point of `mvPolyNatCocone R` is `MvPolynomial ℕ R`. -/
@[simp, grind =] theorem mvPolyNatCocone_pt :
    (mvPolyNatCocone R).pt = CommAlgCat.of R (MvPolynomial ℕ R) := rfl

/-- The `n`-th cocone leg of `mvPolyNatCocone R` renames `Fin n.down` into `ℕ` via coercion. -/
@[grind =] theorem mvPolyNatCocone_ι_app_apply (n : ULift.{u} ℕ)
    (p : MvPolynomial (Fin n.down) R) :
    (mvPolyNatCocone R).ι.app n p = MvPolynomial.rename (fun i : Fin n.down ↦ (i : ℕ)) p := rfl

/-- `mvPolyNatCocone R` is a colimit cocone in `CommAlgCat.{u} R`. -/
noncomputable def mvPolyNatCoconeIsColimit : IsColimit (mvPolyNatCocone R) where
  desc s :=
    let g : ℕ → s.pt := fun m ↦ (s.ι.app (ULift.up (m + 1))).hom (MvPolynomial.X (Fin.last m))
    CommAlgCat.ofHom (MvPolynomial.aeval (R := R) g)
  fac s n := by
    let g : ℕ → s.pt := fun m ↦ (s.ι.app (ULift.up (m + 1))).hom (MvPolynomial.X (Fin.last m))
    refine CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun i ↦ ?_)
    let u : ULift.up ((i : ℕ) + 1) ⟶ n := homOfLE (ULift.up_le.mpr i.isLt)
    have hw := ConcreteCategory.congr_hom (s.w u) (MvPolynomial.X (Fin.last (i : ℕ)))
    have lhs_eq :
        (((mvPolyNatCocone R).ι.app n ≫ CommAlgCat.ofHom (MvPolynomial.aeval (R := R) g)).hom)
          (MvPolynomial.X i) = g (i : ℕ) := by
      change MvPolynomial.aeval (R := R) g
        ((MvPolynomial.rename fun j : Fin n.down ↦ (j : ℕ)) (MvPolynomial.X i)) = g (i : ℕ)
      rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
    have rhs_eq : ((mvPolyFinDiagram R).map u ≫ s.ι.app n).hom (MvPolynomial.X (Fin.last (i : ℕ))) =
        (s.ι.app n).hom (MvPolynomial.X i) := by
      change (s.ι.app n).hom ((MvPolynomial.rename (Fin.castLE i.isLt))
        (MvPolynomial.X (Fin.last (i : ℕ)))) = _
      rw [MvPolynomial.rename_X]; rfl
    exact lhs_eq.trans (hw.symm.trans rhs_eq)
  uniq s m hm := by
    let g : ℕ → s.pt := fun k ↦ (s.ι.app (ULift.up (k + 1))).hom (MvPolynomial.X (Fin.last k))
    refine CommAlgCat.hom_ext (MvPolynomial.algHom_ext fun k ↦ ?_)
    have hw := ConcreteCategory.congr_hom (hm (ULift.up (k + 1))) (MvPolynomial.X (Fin.last k))
    have hmk : ((mvPolyNatCocone R).ι.app (ULift.up (k + 1)) ≫ m).hom
        (MvPolynomial.X (Fin.last k)) = m.hom (MvPolynomial.X k) := by
      change m.hom ((MvPolynomial.rename fun i : Fin (k + 1) ↦ (i : ℕ))
        (MvPolynomial.X (Fin.last k))) = _
      rw [MvPolynomial.rename_X]; rfl
    exact hmk.symm.trans (hw.trans (MvPolynomial.aeval_X g k).symm)

private theorem not_exists_fin_mvPolynomial_X [Nontrivial R] (n : ℕ) :
    ¬ ∃ p : MvPolynomial (Fin n) R,
      MvPolynomial.rename (R := R) (fun i : Fin n ↦ (i : ℕ)) p = MvPolynomial.X n := by
  rintro ⟨p, hp⟩
  let φ₀ : MvPolynomial ℕ R →ₐ[R] R := MvPolynomial.aeval fun _ : ℕ ↦ (0 : R)
  let φ₁ : MvPolynomial ℕ R →ₐ[R] R := MvPolynomial.aeval fun m : ℕ ↦ if m = n then 1 else 0
  have heq : φ₁ (MvPolynomial.rename (fun i : Fin n ↦ (i : ℕ)) p) =
      φ₀ (MvPolynomial.rename (fun i : Fin n ↦ (i : ℕ)) p) := by
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
    congr 1; ext i; simp [Nat.ne_of_lt i.isLt]
  rw [hp] at heq; simp [φ₀, φ₁] at heq

/-- Over any nontrivial commutative ring `R`, `natTupleFunctor R` (`A ↦ (ℕ → A)`) fails stage
surjectivity on `MvPolynomial ℕ R = colim_n MvPolynomial (Fin n) R`, so is not limit preserving. -/
theorem not_isLimitPreserving_natTupleFunctor [Nontrivial R] :
    ¬ IsLimitPreserving (natTupleFunctor R) := by
  intro hF
  obtain ⟨n, ξn, hξ⟩ := hF.exists_stage_of_isColimit (mvPolyNatCoconeIsColimit R)
    (fun m : ℕ ↦ (MvPolynomial.X m : MvPolynomial ℕ R))
  exact not_exists_fin_mvPolynomial_X R n.down ⟨ξn n.down, congrFun hξ n.down⟩
end AlgebraWitnesses
end CommAlgCat

namespace AlgebraicGeometry
section OverSchemeTowers
variable {S : Scheme.{u}}

/-- A contravariant presheaf `F : (Over S)ᵒᵖ ⥤ Type v` is *limit preserving across qcqs towers* if
for every `u`-small cofiltered diagram `D : I ⥤ Over S` of qcqs `S`-schemes with affine transition
morphisms, `F` sends `D.op` colimits to colimits in `Type v`. -/
class IsQcqsTowerLimitPreserving (F : (Over S)ᵒᵖ ⥤ Type v) : Prop where
  /-- Preservation of colimits along `D.op` for qcqs `S`-towers with affine transitions. -/
  preservesColimit :
    ∀ {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Over S)
      [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f).left]
      [∀ i : I, CompactSpace (D.obj i).left] [∀ i : I, QuasiSeparatedSpace (D.obj i).left],
      PreservesColimit D.op F

attribute [instance] IsQcqsTowerLimitPreserving.preservesColimit

/-- Unfolding characterization of `IsQcqsTowerLimitPreserving` in terms of `PreservesColimit` on
all `u`-small cofiltered qcqs `S`-towers with affine transitions. -/
@[grind =] theorem isQcqsTowerLimitPreserving_iff (F : (Over S)ᵒᵖ ⥤ Type v) :
    IsQcqsTowerLimitPreserving F ↔
      ∀ {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Over S)
        [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f).left]
        [∀ i : I, CompactSpace (D.obj i).left] [∀ i : I, QuasiSeparatedSpace (D.obj i).left],
        PreservesColimit D.op F :=
  ⟨fun h ↦ h.preservesColimit, fun h ↦ ⟨h⟩⟩

/-- A contravariant presheaf `F : (Over S)ᵒᵖ ⥤ Type v` is *limit preserving on affine `S`-towers*
(Artin's Axiom `[1]` over `S`) if for every `u`-small cofiltered diagram `D : I ⥤ Over S` of
affine `S`-schemes, `F` preserves the colimit of `D.op`. -/
class IsAffineTowerLimitPreserving (F : (Over S)ᵒᵖ ⥤ Type v) : Prop where
  /-- Preservation of colimits along `D.op` for cofiltered diagrams of affine `S`-schemes. -/
  preservesColimit : ∀ {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Over S)
    [∀ i : I, IsAffine (D.obj i).left], PreservesColimit D.op F

attribute [instance] IsAffineTowerLimitPreserving.preservesColimit

/-- Unfolding characterization of `IsAffineTowerLimitPreserving` in terms of `PreservesColimit` on
all `u`-small cofiltered diagrams of affine `S`-schemes. -/
@[grind =] theorem isAffineTowerLimitPreserving_iff (F : (Over S)ᵒᵖ ⥤ Type v) :
    IsAffineTowerLimitPreserving F ↔ ∀ {I : Type u} [SmallCategory I] [IsCofiltered I]
      (D : I ⥤ Over S) [∀ i : I, IsAffine (D.obj i).left], PreservesColimit D.op F :=
  ⟨fun h ↦ h.preservesColimit, fun h ↦ ⟨h⟩⟩

namespace IsQcqsTowerLimitPreserving

/-- Every qcqs-tower limit-preserving presheaf over `S` is affine-tower limit preserving. -/
instance toIsAffineTowerLimitPreserving (F : (Over S)ᵒᵖ ⥤ Type v)
    [IsQcqsTowerLimitPreserving F] : IsAffineTowerLimitPreserving F where
  preservesColimit _ := inferInstance

end IsQcqsTowerLimitPreserving

/-- Concrete stage-factorization and germinal-injectivity characterization of
`IsQcqsTowerLimitPreserving` for limit cones `c : Cone D` in `Over S`. -/
theorem isQcqsTowerLimitPreserving_iff_forall_isLimit (F : (Over S)ᵒᵖ ⥤ Type v) :
    IsQcqsTowerLimitPreserving F ↔
      ∀ {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Over S)
        [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f).left]
        [∀ i : I, CompactSpace (D.obj i).left] [∀ i : I, QuasiSeparatedSpace (D.obj i).left]
        (c : Cone D), IsLimit c →
          (∀ ξ : F.obj (op c.pt), ∃ (i : I) (ξi : F.obj (op (D.obj i))),
            F.map (c.π.app i).op ξi = ξ) ∧
          (∀ {i j : I} (ξi : F.obj (op (D.obj i))) (ξj : F.obj (op (D.obj j))),
            F.map (c.π.app i).op ξi = F.map (c.π.app j).op ξj →
              ∃ (k : I) (u : k ⟶ i) (v : k ⟶ j),
                F.map (D.map u).op ξi = F.map (D.map v).op ξj) := by
  rw [isQcqsTowerLimitPreserving_iff]
  exact ⟨fun H _ _ _ D _ _ _ ↦ (preservesColimit_op_iff_cone D F).mp (H D),
    fun H _ _ _ D _ _ _ ↦ (preservesColimit_op_iff_cone D F).mpr (H D)⟩

/-- Concrete stage-factorization and germinal-injectivity characterization of
`IsAffineTowerLimitPreserving` for limit cones `c : Cone D` of affine `S`-schemes. -/
theorem isAffineTowerLimitPreserving_iff_forall_isLimit (F : (Over S)ᵒᵖ ⥤ Type v) :
    IsAffineTowerLimitPreserving F ↔
      ∀ {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Over S)
        [∀ i : I, IsAffine (D.obj i).left] (c : Cone D), IsLimit c →
          (∀ ξ : F.obj (op c.pt), ∃ (i : I) (ξi : F.obj (op (D.obj i))),
            F.map (c.π.app i).op ξi = ξ) ∧
          (∀ {i j : I} (ξi : F.obj (op (D.obj i))) (ξj : F.obj (op (D.obj j))),
            F.map (c.π.app i).op ξi = F.map (c.π.app j).op ξj →
              ∃ (k : I) (u : k ⟶ i) (v : k ⟶ j),
                F.map (D.map u).op ξi = F.map (D.map v).op ξj) := by
  rw [isAffineTowerLimitPreserving_iff]
  exact ⟨fun H _ _ _ D _ ↦ (preservesColimit_op_iff_cone D F).mp (H D),
    fun H _ _ _ D _ ↦ (preservesColimit_op_iff_cone D F).mpr (H D)⟩

/-- Natural isomorphism invariance of `IsQcqsTowerLimitPreserving`. -/
theorem IsQcqsTowerLimitPreserving.of_iso {F G : (Over S)ᵒᵖ ⥤ Type v}
    [IsQcqsTowerLimitPreserving F] (e : F ≅ G) : IsQcqsTowerLimitPreserving G :=
  ⟨fun D ↦ preservesColimit_of_natIso D.op e⟩

/-- Natural isomorphism invariance of `IsAffineTowerLimitPreserving`. -/
theorem IsAffineTowerLimitPreserving.of_iso {F G : (Over S)ᵒᵖ ⥤ Type v}
    [IsAffineTowerLimitPreserving F] (e : F ≅ G) : IsAffineTowerLimitPreserving G :=
  ⟨fun D ↦ preservesColimit_of_natIso D.op e⟩

/-- For any `S`-scheme `X : Over S` locally of finite presentation over `S`, `yoneda.obj X` is
limit preserving across all cofiltered qcqs `S`-towers with affine transitions (Stacks Tag 01ZC). -/
instance instIsQcqsTowerLimitPreservingYoneda (X : Over S) [LocallyOfFinitePresentation X.hom] :
    IsQcqsTowerLimitPreserving (yoneda.obj X) where
  preservesColimit D := Scheme.preservesColimit_yoneda D X

/-- For any `S`-scheme `X : Over S` locally of finite presentation over `S`, `yoneda.obj X` is
limit preserving on affine `S`-towers. -/
instance instIsAffineTowerLimitPreservingYoneda (X : Over S) [LocallyOfFinitePresentation X.hom] :
    IsAffineTowerLimitPreserving (yoneda.obj X) := inferInstance
end OverSchemeTowers
end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Spaces
open _root_.AlgebraicGeometry

/-- A global scheme presheaf `F : SchemePresheaf.{u}` (`Scheme.{u}ᵒᵖ ⥤ Type u`) is *limit
preserving* (Artin's Axiom `[1]`) if it sends every `u`-small cofiltered limit of affine schemes to
a filtered colimit of sets. -/
class IsLimitPreservingPresheaf (F : SchemePresheaf.{u}) : Prop where
  /-- Preservation of colimits along `D.op` for cofiltered diagrams of affine schemes. -/
  preservesColimit : ∀ {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ i : I, IsAffine (D.obj i)], PreservesColimit D.op F

attribute [instance] IsLimitPreservingPresheaf.preservesColimit

/-- Unfolding characterization of `IsLimitPreservingPresheaf` in terms of `PreservesColimit` on all
`u`-small cofiltered diagrams of affine schemes. -/
@[grind =] theorem isLimitPreservingPresheaf_iff (F : SchemePresheaf.{u}) :
    IsLimitPreservingPresheaf F ↔ ∀ {I : Type u} [SmallCategory I] [IsCofiltered I]
      (D : I ⥤ Scheme.{u}) [∀ i : I, IsAffine (D.obj i)], PreservesColimit D.op F :=
  ⟨fun h ↦ h.preservesColimit, fun h ↦ ⟨h⟩⟩

/-- Concrete stage-factorization and germinal-injectivity characterization of
`IsLimitPreservingPresheaf` on limit cones of affine schemes. -/
theorem isLimitPreservingPresheaf_iff_forall_isLimit (F : SchemePresheaf.{u}) :
    IsLimitPreservingPresheaf F ↔
      ∀ {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
        [∀ i : I, IsAffine (D.obj i)] (c : Cone D), IsLimit c →
          (∀ ξ : F.obj (op c.pt), ∃ (i : I) (ξi : F.obj (op (D.obj i))),
            F.map (c.π.app i).op ξi = ξ) ∧
          (∀ {i j : I} (ξi : F.obj (op (D.obj i))) (ξj : F.obj (op (D.obj j))),
            F.map (c.π.app i).op ξi = F.map (c.π.app j).op ξj →
              ∃ (k : I) (u : k ⟶ i) (v : k ⟶ j),
                F.map (D.map u).op ξi = F.map (D.map v).op ξj) := by
  rw [isLimitPreservingPresheaf_iff]
  exact ⟨fun H _ _ _ D _ ↦ (preservesColimit_op_iff_cone D F).mp (H D),
    fun H _ _ _ D _ ↦ (preservesColimit_op_iff_cone D F).mpr (H D)⟩

/-- Natural isomorphism invariance of `IsLimitPreservingPresheaf`. -/
theorem IsLimitPreservingPresheaf.of_iso {F G : SchemePresheaf.{u}}
    [IsLimitPreservingPresheaf F] (e : F ≅ G) : IsLimitPreservingPresheaf G :=
  ⟨fun D ↦ preservesColimit_of_natIso D.op e⟩

/-- Two naturally isomorphic scheme presheaves are simultaneously limit preserving. -/
theorem isLimitPreservingPresheaf_congr {F G : SchemePresheaf.{u}} (e : F ≅ G) :
    IsLimitPreservingPresheaf F ↔ IsLimitPreservingPresheaf G :=
  ⟨fun _ ↦ IsLimitPreservingPresheaf.of_iso e, fun _ ↦ IsLimitPreservingPresheaf.of_iso e.symm⟩

/-- Every presheaf `T` that is terminal in `SchemePresheaf.{u}` is limit preserving. -/
theorem isLimitPreservingPresheaf_of_isTerminal {T : SchemePresheaf.{u}} (hT : IsTerminal T) :
    IsLimitPreservingPresheaf T := by
  have hSub : ∀ X : Scheme.{u}ᵒᵖ, Subsingleton (T.obj X) := fun _ ↦
    ⟨fun _ _ ↦ yonedaEquiv.symm.injective (hT.hom_ext _ _)⟩
  have hDef : ∀ X : Scheme.{u}ᵒᵖ, T.obj X := fun X ↦ yonedaEquiv (hT.from (yoneda.obj X.unop))
  refine ⟨fun {I _ _} D _ ↦ ⟨fun {c} _ ↦ ⟨Types.FilteredColimit.isColimitOf' (D.op ⋙ T)
    (T.mapCocone c) (fun _ ↦ ⟨op (IsCofiltered.nonempty (C := I)).some, hDef _, (hSub _).elim _ _⟩)
    (fun i _ _ _ ↦ ⟨i, 𝟙 i, (hSub _).elim _ _⟩)⟩⟩⟩

/-- The constant singleton presheaf `Functor.const _ PUnit` on `Scheme.{u}` is limit preserving. -/
instance instIsLimitPreservingPresheafConstPUnit :
    IsLimitPreservingPresheaf ((Functor.const Scheme.{u}ᵒᵖ).obj PUnit.{u + 1}) where
  preservesColimit _ := ⟨fun {_} _ ↦ ⟨Types.FilteredColimit.isColimitOf' _ _
    (fun ⟨⟩ ↦ ⟨op IsCofiltered.nonempty.some, PUnit.unit, rfl⟩) (fun i ⟨⟩ ⟨⟩ _ ↦ ⟨i, 𝟙 i, rfl⟩)⟩⟩

/-- The terminal scheme presheaf `⊤_ SchemePresheaf.{u}` is limit preserving. -/
instance instIsLimitPreservingPresheafTerminal :
    IsLimitPreservingPresheaf (⊤_ SchemePresheaf.{u}) :=
  isLimitPreservingPresheaf_of_isTerminal terminalIsTerminal

private noncomputable def isColimitYonedaOverPost {I : Type u} [SmallCategory I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) [∀ i : I, IsAffine (D.obj i)] {c : Cone D} (hLim : IsLimit c)
    (i₀ : I) {W : Scheme.{u}} (snd : W ⟶ D.obj i₀) [LocallyOfFinitePresentation snd] :
    IsColimit ((yoneda.obj (Over.mk snd)).mapCocone ((Over.conePost D i₀).obj c).op) := by
  let D' : Over i₀ ⥤ Over (D.obj i₀) := Over.post D
  have _ : ∀ {u v : Over i₀} (f : u ⟶ v), IsAffineHom (D'.map f).left := by
    intro u v f; dsimp [D']; infer_instance
  have _ : ∀ u : Over i₀, CompactSpace (D'.obj u).left := by intro u; dsimp [D']; infer_instance
  have _ : ∀ u : Over i₀, QuasiSeparatedSpace (D'.obj u).left := by
    intro u; dsimp [D']; infer_instance
  have _ : LocallyOfFinitePresentation (Over.mk snd).hom := ‹_›
  exact isColimitOfPreserves (yoneda.obj (Over.mk snd)) (Over.isLimitConePost i₀ hLim).op

/-- **Relative-representability ascent for limit-preserving presheaves**: if `α : F ⟶ G` in
`SchemePresheaf.{u}` satisfies `MorphismProperty.presheaf @LocallyOfFinitePresentation α` and `G`
is limit preserving on affine towers, then `F` is limit preserving on affine towers. -/
theorem isLimitPreservingPresheaf_of_presheaf {F G : SchemePresheaf.{u}} (α : F ⟶ G)
    (hα : MorphismProperty.presheaf @LocallyOfFinitePresentation α)
    [IsLimitPreservingPresheaf G] : IsLimitPreservingPresheaf F := by
  refine ⟨fun {I _ _} D _ ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have hLim : IsLimit c.unop := hc.unop
  have hcG : IsColimit (G.mapCocone c) := isColimitOfPreserves G hc
  refine Types.FilteredColimit.isColimitOf' (F := D.op ⋙ F) (t := F.mapCocone c) ?_ ?_
  · intro x
    obtain ⟨j₀, y₀, hy₀⟩ := Types.jointly_surjective_of_isColimit hcG (α.app c.pt x)
    let i₀ : I := j₀.unop; let g₀ : yoneda.obj (D.obj i₀) ⟶ G := yonedaEquiv.symm y₀
    let snd : hα.rep.pullback g₀ ⟶ D.obj i₀ := hα.rep.snd g₀
    let fst : yoneda.obj (hα.rep.pullback g₀) ⟶ F := hα.rep.fst g₀
    have _ : LocallyOfFinitePresentation snd := hα.property_snd g₀
    have hcomm : yonedaEquiv.symm x ≫ α = yoneda.map (c.unop.π.app i₀) ≫ g₀ :=
      yonedaEquiv.injective (by
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yonedaEquiv_naturality,
          Equiv.apply_symm_apply]; exact hy₀.symm)
    let s : c.pt.unop ⟶ hα.rep.pullback g₀ :=
      hα.rep.lift (yonedaEquiv.symm x) (c.unop.π.app i₀) hcomm
    obtain ⟨u, uHom, huHom⟩ := Types.jointly_surjective_of_isColimit
      (isColimitYonedaOverPost D hLim i₀ snd)
      (Over.homMk s (hα.rep.lift_snd (yonedaEquiv.symm x) (c.unop.π.app i₀) hcomm))
    let k : I := u.unop.left
    let xk : F.obj (op (D.obj k)) := yonedaEquiv (yoneda.map uHom.left ≫ fst)
    refine ⟨op k, xk, ?_⟩
    have hπk : c.unop.π.app k ≫ uHom.left = s := congrArg CommaMorphism.left huHom
    have hEq : (F.mapCocone c).ι.app (op k) xk = F.map (c.unop.π.app k).op xk := rfl
    rw [hEq, yonedaEquiv_naturality, ← Category.assoc, ← Functor.map_comp, hπk,
      hα.rep.lift_fst (yonedaEquiv.symm x) (c.unop.π.app i₀) hcomm, Equiv.apply_symm_apply]
  · intro j x₁ x₂ hx
    have hαx : (G.mapCocone c).ι.app j (α.app (D.op.obj j) x₁) =
        (G.mapCocone c).ι.app j (α.app (D.op.obj j) x₂) := by
      change G.map (c.ι.app j) (α.app (D.op.obj j) x₁) = G.map (c.ι.app j) (α.app (D.op.obj j) x₂)
      rw [← NatTrans.naturality_apply α (c.ι.app j) x₁,
        ← NatTrans.naturality_apply α (c.ι.app j) x₂]
      exact congrArg (α.app c.pt) hx
    obtain ⟨j₀, f₀, hf₀⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcG
      (α.app (D.op.obj j) x₁) (α.app (D.op.obj j) x₂)).mp hαx
    let i₀ : I := j₀.unop
    let x₁' : F.obj (op (D.obj i₀)) := F.map (D.op.map f₀) x₁
    let x₂' : F.obj (op (D.obj i₀)) := F.map (D.op.map f₀) x₂
    let g₀ : yoneda.obj (D.obj i₀) ⟶ G := yonedaEquiv.symm (α.app (op (D.obj i₀)) x₁')
    let snd : hα.rep.pullback g₀ ⟶ D.obj i₀ := hα.rep.snd g₀
    let fst : yoneda.obj (hα.rep.pullback g₀) ⟶ F := hα.rep.fst g₀
    have _ : LocallyOfFinitePresentation snd := hα.property_snd g₀
    have hy₀ : α.app (op (D.obj i₀)) x₂' = α.app (op (D.obj i₀)) x₁' := by
      change α.app (D.op.obj j₀) (F.map (D.op.map f₀) x₂) =
        α.app (D.op.obj j₀) (F.map (D.op.map f₀) x₁)
      rw [NatTrans.naturality_apply α (D.op.map f₀) x₂,
        NatTrans.naturality_apply α (D.op.map f₀) x₁]
      exact hf₀.symm
    have hcomm₁ : yonedaEquiv.symm x₁' ≫ α = yoneda.map (𝟙 (D.obj i₀)) ≫ g₀ :=
      yonedaEquiv.injective (by simp [g₀, yonedaEquiv_comp])
    have hcomm₂ : yonedaEquiv.symm x₂' ≫ α = yoneda.map (𝟙 (D.obj i₀)) ≫ g₀ :=
      yonedaEquiv.injective (by simp [g₀, yonedaEquiv_comp, hy₀])
    let s₁ := hα.rep.lift (yonedaEquiv.symm x₁') (𝟙 (D.obj i₀)) hcomm₁
    let s₂ := hα.rep.lift (yonedaEquiv.symm x₂') (𝟙 (D.obj i₀)) hcomm₂
    have hs₁_fst : yoneda.map s₁ ≫ fst = yonedaEquiv.symm x₁' := hα.rep.lift_fst _ _ hcomm₁
    have hs₂_fst : yoneda.map s₂ ≫ fst = yonedaEquiv.symm x₂' := hα.rep.lift_fst _ _ hcomm₂
    have hs₁_snd : s₁ ≫ snd = 𝟙 (D.obj i₀) := hα.rep.lift_snd _ _ hcomm₁
    have hs₂_snd : s₂ ≫ snd = 𝟙 (D.obj i₀) := hα.rep.lift_snd _ _ hcomm₂
    have hπ_eq : c.unop.π.app i₀ ≫ s₁ = c.unop.π.app i₀ ≫ s₂ := by
      apply hα.rep.hom_ext (g := g₀)
      · rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hs₁_fst, hs₂_fst,
          yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left]
        congr 1
        have hw : c.ι.app j = D.op.map f₀ ≫ c.ι.app j₀ := (c.w f₀).symm
        have h1 : F.map (c.unop.π.app i₀).op x₁' = (F.mapCocone c).ι.app j x₁ := by
          change F.map (c.ι.app j₀) (F.map (D.op.map f₀) x₁) = F.map (c.ι.app j) x₁
          rw [← Functor.map_comp_apply, ← hw]
        have h2 : F.map (c.unop.π.app i₀).op x₂' = (F.mapCocone c).ι.app j x₂ := by
          change F.map (c.ι.app j₀) (F.map (D.op.map f₀) x₂) = F.map (c.ι.app j) x₂
          rw [← Functor.map_comp_apply, ← hw]
        rw [h1, h2, hx]
      · rw [Category.assoc, Category.assoc, hs₁_snd, hs₂_snd]
    let s₁Over : (Over.post D).obj (Over.mk (𝟙 i₀)) ⟶ Over.mk snd :=
      Over.homMk s₁ (by dsimp; rw [hs₁_snd, D.map_id])
    let s₂Over : (Over.post D).obj (Over.mk (𝟙 i₀)) ⟶ Over.mk snd :=
      Over.homMk s₂ (by dsimp; rw [hs₂_snd, D.map_id])
    obtain ⟨u₁, fu₁, hfu₁⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitYonedaOverPost D hLim i₀ snd) s₁Over s₂Over).mp (Over.OverMorphism.ext hπ_eq)
    let fk : u₁.unop.left ⟶ i₀ := fu₁.unop.left
    have hfk_eq : D.map fk ≫ s₁ = D.map fk ≫ s₂ := congrArg CommaMorphism.left hfu₁
    refine ⟨op u₁.unop.left, (fk ≫ f₀.unop).op, ?_⟩
    change F.map (D.map (fk ≫ f₀.unop)).op x₁ = F.map (D.map (fk ≫ f₀.unop)).op x₂
    rw [D.map_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    change F.map (D.map fk).op x₁' = F.map (D.map fk).op x₂'
    apply yonedaEquiv.symm.injective
    rw [← yonedaEquiv_symm_naturality_left, ← yonedaEquiv_symm_naturality_left, ← hs₁_fst,
      ← hs₂_fst, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hfk_eq]

/-- For a morphism of schemes `f : X ⟶ Y` locally of finite presentation, if `yoneda.obj Y` is a
limit-preserving scheme presheaf, then `yoneda.obj X` is also limit preserving. -/
theorem isLimitPreservingPresheaf_yoneda_of_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [IsLimitPreservingPresheaf (yoneda.obj Y)] :
    IsLimitPreservingPresheaf (yoneda.obj X) :=
  have _ : MorphismProperty.RespectsIso @LocallyOfFinitePresentation.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  isLimitPreservingPresheaf_of_presheaf (yoneda.map f)
    (MorphismProperty.relative_map ‹LocallyOfFinitePresentation f›)

/-- If `S : Scheme.{u}` is terminal, then for every `f : X ⟶ S` locally of finite presentation,
`yoneda.obj X : SchemePresheaf.{u}` is limit preserving. -/
theorem isLimitPreservingPresheaf_yoneda_of_isTerminal {X S : Scheme.{u}} (f : X ⟶ S)
    (hS : IsTerminal S) [LocallyOfFinitePresentation f] :
    IsLimitPreservingPresheaf (yoneda.obj X) := by
  have _ : IsLimitPreservingPresheaf (yoneda.obj S) :=
    isLimitPreservingPresheaf_of_isTerminal (IsTerminal.isTerminalObj yoneda S hS)
  exact isLimitPreservingPresheaf_yoneda_of_hom f

/-- Any scheme `X : Scheme.{u}` locally of finite presentation over `Spec (ULift.{u} ℤ)` has a
limit-preserving global functor of points `yoneda.obj X : SchemePresheaf.{u}`. -/
theorem isLimitPreservingPresheaf_yoneda_of_specULiftZ {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of (ULift.{u} ℤ))) [LocallyOfFinitePresentation f] :
    IsLimitPreservingPresheaf (yoneda.obj X) :=
  isLimitPreservingPresheaf_yoneda_of_isTerminal f specULiftZIsTerminal

/-- Any scheme `X : Scheme.{0}` locally of finite presentation over `Spec ℤ` has a limit-preserving
global functor of points `yoneda.obj X : SchemePresheaf.{0}`. -/
theorem isLimitPreservingPresheaf_yoneda_of_specZ {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℤ)) [LocallyOfFinitePresentation f] :
    IsLimitPreservingPresheaf (yoneda.obj X) :=
  isLimitPreservingPresheaf_yoneda_of_isTerminal f specZIsTerminal
end TauCeti.AlgebraicGeometry.Spaces

namespace AlgebraicGeometry
/-- For every `n : ℕ`, there is no ring homomorphism from `ℚ` into `ℤ[1/(n+1)!]`. -/
theorem isEmpty_ringHom_rat_localizationAway_factorial (n : ℕ) :
    IsEmpty (ℚ →+* Localization.Away ((Nat.factorial (n + 1) : ℕ) : ℤ)) := by
  refine ⟨fun φ ↦ ?_⟩
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (n + 2)
  let _ : Fact p.Prime := ⟨hp_prime⟩
  have hndvd : ¬ (p ∣ Nat.factorial (n + 1)) := by rw [hp_prime.dvd_factorial]; omega
  have hne : ((Nat.factorial (n + 1) : ℕ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hunit_zmod : IsUnit (algebraMap ℤ (ZMod p) ((Nat.factorial (n + 1) : ℕ) : ℤ)) := by
    rw [eq_intCast, Int.cast_natCast]; exact hne.isUnit
  let ψ : Localization.Away ((Nat.factorial (n + 1) : ℕ) : ℤ) →+* ZMod p :=
    IsLocalization.Away.lift ((Nat.factorial (n + 1) : ℕ) : ℤ) (g := algebraMap ℤ (ZMod p))
      hunit_zmod
  have hp_unit_ZMod : IsUnit (ψ (φ (p : ℚ))) :=
    ((Ne.isUnit (Nat.cast_ne_zero.mpr hp_prime.ne_zero)).map φ).map ψ
  rw [map_natCast, map_natCast, CharP.cast_eq_zero (ZMod p) p] at hp_unit_ZMod
  exact not_isUnit_zero hp_unit_ZMod

/-- Directed diagram `n ↦ ℤ[1/(n+1)!]` in `CommRingCat.{0}` whose filtered colimit is `ℚ`. -/
noncomputable def factorialLocalizationDiagram : ℕ ⥤ CommRingCat.{0} where
  obj n := CommRingCat.of (Localization.Away ((Nat.factorial (n + 1) : ℕ) : ℤ))
  map {m n} f := CommRingCat.ofHom <| IsLocalization.Away.lift ((Nat.factorial (m + 1) : ℕ) : ℤ)
    (g := algebraMap ℤ (Localization.Away ((Nat.factorial (n + 1) : ℕ) : ℤ)))
    (IsLocalization.Away.isUnit_of_dvd _
      (Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial (Nat.add_le_add_right (leOfHom f) 1))))
  map_id n := CommRingCat.hom_ext
    (IsLocalization.ringHom_ext (Submonoid.powers ((Nat.factorial (n + 1) : ℕ) : ℤ))
      (RingHom.ext_int _ _))
  map_comp {l _ _} _ _ := CommRingCat.hom_ext
    (IsLocalization.ringHom_ext (Submonoid.powers ((Nat.factorial (l + 1) : ℕ) : ℤ))
      (RingHom.ext_int _ _))

/-- The `n`-th object of `factorialLocalizationDiagram` is `ℤ[1/(n+1)!]`. -/
@[simp, grind =] theorem factorialLocalizationDiagram_obj (n : ℕ) :
    factorialLocalizationDiagram.obj n =
      CommRingCat.of (Localization.Away ((Nat.factorial (n + 1) : ℕ) : ℤ)) := rfl

/-- Canonical colimit cocone exhibiting `ℚ` as `colim_n ℤ[1/(n+1)!]`. -/
noncomputable def factorialLocalizationCocone : Cocone factorialLocalizationDiagram where
  pt := CommRingCat.of ℚ
  ι := { app n := CommRingCat.ofHom <|
           IsLocalization.Away.lift ((Nat.factorial (n + 1) : ℕ) : ℤ) (g := algebraMap ℤ ℚ) (by
             rw [eq_intCast, Int.cast_natCast]
             exact Ne.isUnit (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))))
         naturality {m _} _ := by
           let _ : Algebra ℤ (factorialLocalizationDiagram.obj m) :=
             inferInstanceAs (Algebra ℤ (Localization.Away ((Nat.factorial (m + 1) : ℕ) : ℤ)))
           let _ : IsLocalization (Submonoid.powers ((Nat.factorial (m + 1) : ℕ) : ℤ))
               (factorialLocalizationDiagram.obj m) :=
             inferInstanceAs
               (IsLocalization _ (Localization.Away ((Nat.factorial (m + 1) : ℕ) : ℤ)))
           exact CommRingCat.hom_ext (IsLocalization.ringHom_ext
             (Submonoid.powers ((Nat.factorial (m + 1) : ℕ) : ℤ)) (RingHom.ext_int _ _)) }

/-- The cocone point of `factorialLocalizationCocone` is `CommRingCat.of ℚ`. -/
@[simp, grind =] theorem factorialLocalizationCocone_pt :
    factorialLocalizationCocone.pt = CommRingCat.of ℚ := rfl

/-- `factorialLocalizationCocone` is a colimit cocone in `CommRingCat.{0}`. -/
noncomputable def factorialLocalizationCoconeIsColimit :
    IsColimit factorialLocalizationCocone where
  desc s :=
    let g0 : ℤ →+* s.pt :=
      (s.ι.app 0).hom.comp (algebraMap ℤ (Localization.Away ((Nat.factorial 1 : ℕ) : ℤ)))
    CommRingCat.ofHom (IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) (g := g0) (by
      rintro ⟨z, hz⟩
      let m : ℕ := z.natAbs
      have hm_pos : 1 ≤ m :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hz))
      have hdvd_nat : m ∣ Nat.factorial (m - 1 + 1) := by
        rw [Nat.sub_add_cancel hm_pos]; exact Nat.dvd_factorial hm_pos le_rfl
      have hdvd_int : z ∣ ((Nat.factorial (m - 1 + 1) : ℕ) : ℤ) :=
        Int.natAbs_dvd.mp (Int.ofNat_dvd.mpr hdvd_nat)
      have hunit_stage :
          IsUnit (algebraMap ℤ (Localization.Away ((Nat.factorial (m - 1 + 1) : ℕ) : ℤ)) z) :=
        IsLocalization.Away.isUnit_of_dvd _ hdvd_int
      have hw : g0 = (s.ι.app (m - 1)).hom.comp
          (algebraMap ℤ (Localization.Away ((Nat.factorial (m - 1 + 1) : ℕ) : ℤ))) :=
        RingHom.ext_int _ _
      rw [hw]; exact hunit_stage.map (s.ι.app (m - 1)).hom))
  fac _ n := by
    let _ : Algebra ℤ (factorialLocalizationDiagram.obj n) :=
      inferInstanceAs (Algebra ℤ (Localization.Away ((Nat.factorial (n + 1) : ℕ) : ℤ)))
    let _ : IsLocalization (Submonoid.powers ((Nat.factorial (n + 1) : ℕ) : ℤ))
        (factorialLocalizationDiagram.obj n) :=
      inferInstanceAs (IsLocalization _ (Localization.Away ((Nat.factorial (n + 1) : ℕ) : ℤ)))
    exact CommRingCat.hom_ext (IsLocalization.ringHom_ext
      (Submonoid.powers ((Nat.factorial (n + 1) : ℕ) : ℤ)) (RingHom.ext_int _ _))
  uniq _ _ _ := by
    let _ : Algebra ℤ factorialLocalizationCocone.pt := inferInstanceAs (Algebra ℤ ℚ)
    let _ : IsLocalization (nonZeroDivisors ℤ) factorialLocalizationCocone.pt :=
      inferInstanceAs (IsLocalization (nonZeroDivisors ℤ) ℚ)
    exact CommRingCat.hom_ext
      (IsLocalization.ringHom_ext (nonZeroDivisors ℤ) (RingHom.ext_int _ _))

/-- Cofiltered affine scheme tower `n ↦ Spec ℤ[1/(n+1)!]` in `Scheme.{0}`. -/
noncomputable def specFactorialDiagram : ℕᵒᵖ ⥤ Scheme.{0} :=
  factorialLocalizationDiagram.op ⋙ Scheme.Spec

/-- Each stage of `specFactorialDiagram` is an affine scheme. -/
instance instIsAffineSpecFactorialDiagramObj (n : ℕᵒᵖ) :
    IsAffine (specFactorialDiagram.obj n) := by dsimp [specFactorialDiagram]; infer_instance

/-- Limit cone exhibiting `Spec ℚ` as `lim_{n ∈ ℕᵒᵖ} Spec ℤ[1/(n+1)!]` in `Scheme.{0}`. -/
noncomputable def specFactorialCone : Cone specFactorialDiagram :=
  Scheme.Spec.mapCone factorialLocalizationCocone.op

/-- `specFactorialCone` is a limit cone in `Scheme.{0}`. -/
noncomputable def specFactorialConeIsLimit : IsLimit specFactorialCone :=
  isLimitOfPreserves Scheme.Spec factorialLocalizationCoconeIsColimit.op

/-- Cofiltered affine tower `n ↦ Spec ℤ[1/(n+1)!]` in `Over (Spec ℤ)`. -/
noncomputable def specFactorialOverTower : ℕᵒᵖ ⥤ Over (Spec (CommRingCat.of ℤ)) where
  obj n := Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap ℤ (Localization.Away ((Nat.factorial (n.unop + 1) : ℕ) : ℤ)))))
  map {_ n} f := Over.homMk (specFactorialDiagram.map f) <|
    (Spec.map_comp (CommRingCat.ofHom (algebraMap ℤ _) :
        CommRingCat.of ℤ ⟶ factorialLocalizationDiagram.obj n.unop)
      (factorialLocalizationDiagram.map f.unop)).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_int _ _)))
  map_id n := Over.OverMorphism.ext (specFactorialDiagram.map_id n)
  map_comp f g := Over.OverMorphism.ext (specFactorialDiagram.map_comp f g)

/-- The underlying scheme of the `n`-th stage of `specFactorialOverTower` is
`Spec ℤ[1/(n.unop+1)!]`. -/
@[simp, grind =] theorem specFactorialOverTower_obj_left (n : ℕᵒᵖ) :
    (specFactorialOverTower.obj n).left =
      Spec (CommRingCat.of (Localization.Away ((Nat.factorial (n.unop + 1) : ℕ) : ℤ))) := rfl

/-- Each stage of `specFactorialOverTower` is an affine scheme over `Spec ℤ`. -/
instance instIsAffineSpecFactorialOverTowerObj (n : ℕᵒᵖ) :
    IsAffine (specFactorialOverTower.obj n).left := by
  rw [specFactorialOverTower_obj_left]; infer_instance

/-- Limit cone exhibiting `Spec ℚ ⟶ Spec ℤ` as `lim_{n ∈ ℕᵒᵖ} Spec ℤ[1/(n+1)!]` in
`Over (Spec ℤ)`. -/
noncomputable def specFactorialOverCone : Cone specFactorialOverTower where
  pt := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))
  π := { app n := Over.homMk (specFactorialCone.π.app n) <|
           (Spec.map_comp (CommRingCat.ofHom (algebraMap ℤ _) :
               CommRingCat.of ℤ ⟶ factorialLocalizationDiagram.obj n.unop)
             (factorialLocalizationCocone.ι.app n.unop)).symm.trans
             (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext_int _ _)))
         naturality {_ _} f := Over.OverMorphism.ext (specFactorialCone.π.naturality f) }

/-- The underlying scheme of the cone point of `specFactorialOverCone` is `Spec ℚ`. -/
@[simp, grind =] theorem specFactorialOverCone_pt_left :
    specFactorialOverCone.pt.left = Spec (CommRingCat.of ℚ) := rfl

/-- `specFactorialOverCone` is a limit cone in `Over (Spec ℤ)`. -/
noncomputable def specFactorialOverConeIsLimit : IsLimit specFactorialOverCone :=
  isLimitOfReflects (Over.forget (Spec (CommRingCat.of ℤ))) specFactorialConeIsLimit

/-- The representable presheaf `Hom_{Spec ℤ}(-, Spec ℚ)` is not affine-tower limit preserving on
`Over (Spec ℤ)`, witnessed by `Spec ℚ = lim_n Spec ℤ[1/(n+1)!]`. -/
theorem not_isAffineTowerLimitPreserving_yoneda_spec_rat_int :
    ¬ IsAffineTowerLimitPreserving
      (yoneda.obj (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))))) := by
  intro hF
  obtain ⟨hsurj, _⟩ := (isAffineTowerLimitPreserving_iff_forall_isLimit _).mp hF
    specFactorialOverTower specFactorialOverCone specFactorialOverConeIsLimit
  obtain ⟨n, ξn, _⟩ := hsurj (𝟙 specFactorialOverCone.pt)
  let φ : CommRingCat.of ℚ ⟶
      CommRingCat.of (Localization.Away ((Nat.factorial (n.unop + 1) : ℕ) : ℤ)) :=
    (Scheme.Spec.preimage ξn.left).unop
  exact (isEmpty_ringHom_rat_localizationAway_factorial n.unop).false φ.hom

/-- `Hom_{Spec ℤ}(-, Spec ℚ)` is not qcqs-tower limit preserving on `Over (Spec ℤ)`. -/
theorem not_isQcqsTowerLimitPreserving_yoneda_spec_rat_int :
    ¬ IsQcqsTowerLimitPreserving
      (yoneda.obj (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))))) :=
  fun _ ↦ not_isAffineTowerLimitPreserving_yoneda_spec_rat_int inferInstance

/-- The morphism `Spec ℚ ⟶ Spec ℤ` is not locally of finite presentation. -/
theorem not_locallyOfFinitePresentation_spec_rat_int :
    ¬ LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ))) :=
  fun h ↦
    let _ : LocallyOfFinitePresentation
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))).hom := h
    not_isAffineTowerLimitPreserving_yoneda_spec_rat_int inferInstance
end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Spaces
open _root_.AlgebraicGeometry

/-- Globally in `SchemePresheaf.{0}`, `yoneda.obj (Spec ℚ)` is not limit preserving across affine
towers, witnessed by `Spec ℚ = lim_n Spec ℤ[1/(n+1)!]`. -/
theorem not_isLimitPreservingPresheaf_yoneda_spec_rat :
    ¬ IsLimitPreservingPresheaf (yoneda.obj (Spec (CommRingCat.of ℚ))) := by
  intro hF
  obtain ⟨hsurj, _⟩ := (isLimitPreservingPresheaf_iff_forall_isLimit _).mp hF
    specFactorialDiagram specFactorialCone specFactorialConeIsLimit
  obtain ⟨n, ξn, _⟩ := hsurj (𝟙 specFactorialCone.pt)
  let φ : CommRingCat.of ℚ ⟶
      CommRingCat.of (Localization.Away ((Nat.factorial (n.unop + 1) : ℕ) : ℤ)) :=
    (Scheme.Spec.preimage ξn).unop
  exact (isEmpty_ringHom_rat_localizationAway_factorial n.unop).false φ.hom
end TauCeti.AlgebraicGeometry.Spaces
