module

public import PaperLib.CategoryTheory.FiberedCategory.InternalCategory.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
public import Mathlib.CategoryTheory.SingleObj

/-!
# Internal Delooping of Group Objects, Single-Object Realization, and Lifting Properties

This module constructs the internal delooping `InternalCategory.delooping G` of an internal group
object `G` in any Cartesian monoidal category `C`, establishes two-sided generalized inversion and
uniqueness of inverses, proves that delooping assembles into a full and faithful functor
`Grp.deloopingFunctor : Grp C ⥤ InternalCategory C`, identifies the delooping of any group in
`Type` with `InternalCategory.ofSmallCategory` on `SingleObj`, characterizes the right lifting
property of `toUnit G : G ⟶ 𝟙_ C` against arbitrary morphisms, proves that every group object in
`Type u` has the right lifting property against all monomorphisms, and exhibits a concrete group
object in the Sierpiński arrow category `Fin 2 ⥤ Type` failing the right lifting property against a
monomorphism.

## Main definitions

- `PaperLib.CategoryTheory.InternalCategory.delooping`,
  `PaperLib.CategoryTheory.InternalCategory.deloopingMap`: internal delooping of a group object
  `[GrpObj G]` and its functorial action on monoid-object morphisms.
- `PaperLib.CategoryTheory.Grp.deloopingFunctor`,
  `PaperLib.CategoryTheory.Grp.deloopingFunctorFullyFaithful`: full and faithful delooping
  functor `Grp C ⥤ InternalCategory C`.
- `PaperLib.CategoryTheory.Grp.ofTypeGroup`,
  `PaperLib.CategoryTheory.InternalCategory.deloopingOfTypeGroupIsoAsSmallSingleObj`,
  `PaperLib.CategoryTheory.InternalCategory.deloopingOfTypeGroupIsoSingleObj`,
  `PaperLib.CategoryTheory.InternalCategory.deloopingTypeIsoSingleObj`: canonical isomorphisms
  between internal deloopings in `Type` and `InternalCategory.ofSmallCategory` on `SingleObj`.
- `PaperLib.CategoryTheory.InternalCategory.sierpinskiGrpFunctor`,
  `PaperLib.CategoryTheory.InternalCategory.sierpinskiSubterminal`,
  `PaperLib.CategoryTheory.InternalCategory.sierpinskiMono`,
  `PaperLib.CategoryTheory.InternalCategory.sierpinskiWitnessMap`: concrete group object and
  monomorphism counterexample in the Sierpiński arrow topos `Fin 2 ⥤ Type`.

## Main results

- `PaperLib.CategoryTheory.isPullback_fst_snd_toUnit`,
  `PaperLib.CategoryTheory.isPullback_fst_snd_toUnit_lift`: binary products in a Cartesian
  monoidal category as pullbacks over the terminal tensor unit `𝟙_ C`.
- `PaperLib.CategoryTheory.InternalCategory.delooping_compGeneralized`,
  `PaperLib.CategoryTheory.InternalCategory.delooping_compGeneralized_inv_right`,
  `PaperLib.CategoryTheory.InternalCategory.delooping_compGeneralized_inv_left`,
  `PaperLib.CategoryTheory.InternalCategory.delooping_compGeneralized_eq_id_iff_right`,
  `PaperLib.CategoryTheory.InternalCategory.delooping_compGeneralized_eq_id_iff_left`: two-sided
  generalized groupoid inversion and uniqueness of inverses in `delooping G`.
- `PaperLib.CategoryTheory.InternalCategory.isMonHom_of_deloopingHom`,
  `PaperLib.CategoryTheory.Grp.instFullDeloopingFunctor`,
  `PaperLib.CategoryTheory.Grp.instFaithfulDeloopingFunctor`,
  `PaperLib.CategoryTheory.InternalCategory.isIso_toUnit_iff_nonempty_iso_discrete`: fullness and
  faithfulness of `Grp.deloopingFunctor` and discrete-degeneracy criterion.
- `PaperLib.CategoryTheory.InternalCategory.not_exists_iso_discrete_delooping_ofTypeGroup`:
  non-discreteness of the internal delooping of a nontrivial group in `Type u`.
- `PaperLib.CategoryTheory.InternalCategory.hasLiftingProperty_toUnit_iff`,
  `PaperLib.CategoryTheory.InternalCategory.hasLiftingProperty_delooping_src_iff`,
  `PaperLib.CategoryTheory.InternalCategory.hasLiftingProperty_mono_delooping_src_type`,
  `PaperLib.CategoryTheory.InternalCategory.not_hasLiftingProperty_sierpinskiGrpFunctor`,
  `PaperLib.CategoryTheory.InternalCategory.exists_grpObj_mono_not_hasLiftingProperty_functor_fin2`:
  characterization of the right lifting property of `toUnit G`, unconditional lifting against
  monomorphisms in `Type u`, and counterexample in `Fin 2 ⥤ Type`.

## References

- P. T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Oxford University Press,
  2002, `doi:10.1093/oso/9780198515982.001.0001`.
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics,
  vol. 5, Springer-Verlag, 1998, `doi:10.1007/978-1-4757-4721-8`.
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos
  Theory*, Springer-Verlag, 1992.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Category _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.MonObj _root_.CategoryTheory.ConcreteCategory

section DeloopingAndInversion

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- In any Cartesian monoidal category `C`, the binary tensor product `X ⊗ Y` with projections
`fst X Y` and `snd X Y` is a pullback square over the terminal tensor unit `𝟙_ C`. -/
theorem isPullback_fst_snd_toUnit (X Y : C) :
    IsPullback (fst X Y) (snd X Y) (toUnit X) (toUnit Y) where
  w := toUnit_unique _ _
  isLimit' :=
    ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ lift s.fst s.snd)
      (fun s ↦ lift_fst s.fst s.snd)
      (fun s ↦ lift_snd s.fst s.snd)
      (fun s m h₁ h₂ ↦ CartesianMonoidalCategory.hom_ext _ _
        (by rw [h₁, lift_fst]) (by rw [h₂, lift_snd]))⟩

/-- Pullback lifting into `X ⊗ Y` via `isPullback_fst_snd_toUnit` reduces to Cartesian product
lifting `CartesianMonoidalCategory.lift`. -/
@[simp, grind =]
lemma isPullback_fst_snd_toUnit_lift {W X Y : C} (f : W ⟶ X) (g : W ⟶ Y)
    (h : f ≫ toUnit X = g ≫ toUnit Y) :
    (isPullback_fst_snd_toUnit X Y).lift f g h = lift f g :=
  CartesianMonoidalCategory.hom_ext _ _
    (by simp) (by simp)

namespace InternalCategory

open _root_.CategoryTheory.InternalCategory

/-- The internal delooping $\mathbf{B}G$ of a group object `G` in a Cartesian monoidal category
`C`: its object of objects is the terminal tensor unit `𝟙_ C`, its object of morphisms is `G`,
its composable-pair pullback is `G ⊗ G`, its identity morphism is `η[G]`, and its composition
morphism is `μ[G]`. -/
@[expose, simps, implicit_reducible]
def delooping (G : C) [GrpObj G] : InternalCategory C where
  obj := 𝟙_ C
  mor := G
  compDom := G ⊗ G
  src := toUnit G
  tgt := toUnit G
  idMor := η[G]
  fst := CartesianMonoidalCategory.fst G G
  snd := CartesianMonoidalCategory.snd G G
  isPullback := isPullback_fst_snd_toUnit G G
  compMor := μ[G]
  id_src := toUnit_unique _ _
  id_tgt := toUnit_unique _ _
  comp_src := toUnit_unique _ _
  comp_tgt := toUnit_unique _ _
  id_comp_mor := by simp
  comp_id_mor := by simp
  assoc_mor := fun {W} a b c hab hbc ↦ by
    simp [lift_lift_assoc]

/-- Explicit unfolding of `InternalCategory.delooping`. -/
lemma delooping_def (G : C) [GrpObj G] :
    delooping G =
      { obj := 𝟙_ C
        mor := G
        compDom := G ⊗ G
        src := toUnit G
        tgt := toUnit G
        idMor := η[G]
        fst := CartesianMonoidalCategory.fst G G
        snd := CartesianMonoidalCategory.snd G G
        isPullback := isPullback_fst_snd_toUnit G G
        compMor := μ[G]
        id_src := toUnit_unique _ _
        id_tgt := toUnit_unique _ _
        comp_src := toUnit_unique _ _
        comp_tgt := toUnit_unique _ _
        id_comp_mor := (delooping G).id_comp_mor
        comp_id_mor := (delooping G).comp_id_mor
        assoc_mor := (delooping G).assoc_mor } := rfl

/-- Degree-`1` degeneracy `degenZero` on `delooping G` pairs `𝟙 G` with `toUnit G ≫ η[G]`. -/
@[simp, grind =]
lemma delooping_degenZero (G : C) [GrpObj G] :
    degenZero (delooping G) = lift (𝟙 G) (toUnit G ≫ η[G]) := by
  simp [degenZero_def]

/-- Degree-`1` degeneracy `degenOne` on `delooping G` pairs `toUnit G ≫ η[G]` with `𝟙 G`. -/
@[simp, grind =]
lemma delooping_degenOne (G : C) [GrpObj G] :
    degenOne (delooping G) = lift (toUnit G ≫ η[G]) (𝟙 G) := by
  simp [degenOne_def]

/-- Generalized composition in `delooping G` computes `lift f g ≫ μ[G]`. -/
@[simp, grind =]
lemma delooping_compGeneralized {W : C} (G : C) [GrpObj G] (f g : W ⟶ G)
    (hfg : f ≫ (delooping G).tgt = g ≫ (delooping G).src) :
    (delooping G).compGeneralized f g hfg = lift f g ≫ μ[G] := by
  simp [compGeneralized_def]

/-- Right generalized inverse law in `delooping G`: composing `g : W ⟶ G` with `g ≫ ι[G]` yields
the generalized identity `toUnit W ≫ η[G]`. -/
@[grind =]
theorem delooping_compGeneralized_inv_right {W : C} (G : C) [GrpObj G] (g : W ⟶ G) :
    (delooping G).compGeneralized g (g ≫ ι[G]) (toUnit_unique _ _) = toUnit W ≫ η[G] := by
  simp

/-- Left generalized inverse law in `delooping G`: composing `g ≫ ι[G]` with `g : W ⟶ G` yields
the generalized identity `toUnit W ≫ η[G]`. -/
@[grind =]
theorem delooping_compGeneralized_inv_left {W : C} (G : C) [GrpObj G] (g : W ⟶ G) :
    (delooping G).compGeneralized (g ≫ ι[G]) g (toUnit_unique _ _) = toUnit W ≫ η[G] := by
  simp

/-- Uniqueness of right generalized inverses in `delooping G`: a morphism `h : W ⟶ G` satisfies
`compGeneralized g h = toUnit W ≫ η[G]` if and only if `h = g ≫ ι[G]`. -/
theorem delooping_compGeneralized_eq_id_iff_right {W : C} (G : C) [GrpObj G] (g h : W ⟶ G) :
    (delooping G).compGeneralized g h (toUnit_unique _ _) = toUnit W ≫ η[G] ↔ h = g ≫ ι[G] := by
  refine ⟨fun hmul ↦ ?_, ?_⟩
  · rw [delooping_compGeneralized] at hmul
    have h1 := (GrpObj.eq_lift_inv_left h g (toUnit W ≫ η[G])).mpr hmul
    rwa [lift_comp_one_right] at h1
  · rintro rfl
    exact delooping_compGeneralized_inv_right G g

/-- Uniqueness of left generalized inverses in `delooping G`: a morphism `h : W ⟶ G` satisfies
`compGeneralized h g = toUnit W ≫ η[G]` if and only if `h = g ≫ ι[G]`. -/
theorem delooping_compGeneralized_eq_id_iff_left {W : C} (G : C) [GrpObj G] (g h : W ⟶ G) :
    (delooping G).compGeneralized h g (toUnit_unique _ _) = toUnit W ≫ η[G] ↔ h = g ≫ ι[G] := by
  refine ⟨fun hmul ↦ ?_, ?_⟩
  · rw [delooping_compGeneralized] at hmul
    have h1 := (GrpObj.eq_lift_inv_right h (toUnit W ≫ η[G]) g).mpr hmul
    rwa [lift_comp_one_left] at h1
  · rintro rfl
    exact delooping_compGeneralized_inv_left G g

/-- Internal right inverse identity on `mor` for `delooping G`. -/
theorem delooping_compGeneralized_self_inv (G : C) [GrpObj G] :
    (delooping G).compGeneralized (𝟙 G) ι[G] (toUnit_unique _ _) =
      (delooping G).src ≫ (delooping G).idMor := by
  simp

/-- Internal left inverse identity on `mor` for `delooping G`. -/
theorem delooping_compGeneralized_inv_self (G : C) [GrpObj G] :
    (delooping G).compGeneralized ι[G] (𝟙 G) (toUnit_unique _ _) =
      (delooping G).tgt ≫ (delooping G).idMor := by
  simp

/-- Functorial action of a monoid-object morphism `f : G ⟶ H` between group objects on their
internal deloopings. -/
@[expose, simps]
def deloopingMap {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    delooping G ⟶ delooping H where
  obj := 𝟙 (𝟙_ C)
  map := f
  map_src := toUnit_unique _ _
  map_tgt := toUnit_unique _ _
  idMor_map := by
    change η[G] ≫ f = 𝟙 (𝟙_ C) ≫ η[H]
    rw [IsMonHom.one_hom f, Category.id_comp]
  compMor_map := by
    change μ[G] ≫ f = (isPullback_fst_snd_toUnit H H).lift
      (CartesianMonoidalCategory.fst G G ≫ f)
      (CartesianMonoidalCategory.snd G G ≫ f) _ ≫ μ[H]
    rw [isPullback_fst_snd_toUnit_lift]
    have htf : lift (CartesianMonoidalCategory.fst G G ≫ f)
        (CartesianMonoidalCategory.snd G G ≫ f) = f ⊗ₘ f :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [htf, IsMonHom.mul_hom]

/-- Explicit unfolding of `InternalCategory.deloopingMap`. -/
lemma deloopingMap_def {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    deloopingMap f =
      { obj := 𝟙 (𝟙_ C)
        map := f
        map_src := toUnit_unique _ _
        map_tgt := toUnit_unique _ _
        idMor_map := (deloopingMap f).idMor_map
        compMor_map := (deloopingMap f).compMor_map } := rfl

/-- Induced morphism on composable pairs `G ⊗ G ⟶ H ⊗ H` for `deloopingMap f`. -/
@[simp, grind =]
lemma deloopingMap_map₂ {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    InternalFunctor.map₂ (deloopingMap f) = f ⊗ₘ f := by
  apply CartesianMonoidalCategory.hom_ext
  · exact (InternalFunctor.map₂_fst (deloopingMap f)).trans (by simp)
  · exact (InternalFunctor.map₂_snd (deloopingMap f)).trans (by simp)

/-- `deloopingMap` preserves identity morphisms. -/
@[simp, grind =]
lemma deloopingMap_id (G : C) [GrpObj G] :
    deloopingMap (𝟙 G) = 𝟙 (delooping G) := by
  ext <;> rfl

/-- `deloopingMap` preserves composition of monoid-object morphisms. -/
@[simp, grind =]
lemma deloopingMap_comp {G H K : C} [GrpObj G] [GrpObj H] [GrpObj K]
    (f : G ⟶ H) (g : H ⟶ K) [IsMonHom f] [IsMonHom g] :
    deloopingMap (f ≫ g) = deloopingMap f ≫ deloopingMap g := by
  ext
  · exact (Category.id_comp (𝟙 (𝟙_ C))).symm
  · rfl

/-- Every internal functor `φ : delooping G ⟶ delooping H` has an underlying morphism
`φ.map : G ⟶ H` that is a monoid-object homomorphism (`IsMonHom φ.map`). -/
theorem isMonHom_of_deloopingHom {G H : C} [GrpObj G] [GrpObj H]
    (φ : delooping G ⟶ delooping H) : IsMonHom (M := G) (N := H) φ.map where
  one_hom := by
    let f : G ⟶ H := φ.map
    have hobj : φ.obj = 𝟙 (𝟙_ C) := toUnit_unique _ _
    have hid : η[G] ≫ f = φ.obj ≫ η[H] := φ.idMor_map
    rw [hid, hobj]
    exact Category.id_comp (η[H])
  mul_hom := by
    let f : G ⟶ H := φ.map
    have hmul : μ[G] ≫ f = (isPullback_fst_snd_toUnit H H).lift
        (CartesianMonoidalCategory.fst G G ≫ f)
        (CartesianMonoidalCategory.snd G G ≫ f) _ ≫ μ[H] := φ.compMor_map
    rw [hmul, isPullback_fst_snd_toUnit_lift]
    have htf : lift (CartesianMonoidalCategory.fst G G ≫ f)
        (CartesianMonoidalCategory.snd G G ≫ f) = f ⊗ₘ f :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [htf]

end InternalCategory

namespace Grp

variable (C) in
/-- The internal delooping functor `Grp C ⥤ InternalCategory C` sending a bundled group object `G`
to `InternalCategory.delooping G.X` and a group-object morphism `f` to
`InternalCategory.deloopingMap f.hom.hom`. -/
@[expose, simps]
def deloopingFunctor : Grp C ⥤ InternalCategory C where
  obj G := InternalCategory.delooping G.X
  map f := InternalCategory.deloopingMap f.hom.hom
  map_id G := InternalCategory.deloopingMap_id G.X
  map_comp f g := InternalCategory.deloopingMap_comp f.hom.hom g.hom.hom

/-- Explicit unfolding of `Grp.deloopingFunctor`. -/
lemma deloopingFunctor_def :
    deloopingFunctor C =
      { obj := fun G ↦ InternalCategory.delooping G.X
        map := fun f ↦ InternalCategory.deloopingMap f.hom.hom
        map_id := (deloopingFunctor C).map_id
        map_comp := (deloopingFunctor C).map_comp } := rfl

variable (C) in
/-- `Grp.deloopingFunctor C` is fully faithful: internal functors between deloopings biject with
morphisms of internal group objects. -/
def deloopingFunctorFullyFaithful : (deloopingFunctor C).FullyFaithful where
  preimage {G H} φ :=
    let f : G.X ⟶ H.X := φ.map
    have _ : IsMonHom f :=
      InternalCategory.isMonHom_of_deloopingHom (G := G.X) (H := H.X) φ
    _root_.CategoryTheory.Grp.homMk (A := G) (B := H) f
  map_preimage {G H} φ := by
    ext
    · exact toUnit_unique _ _
    · rfl
  preimage_map f := by
    ext
    rfl

/-- Fullness of `Grp.deloopingFunctor C`. -/
instance instFullDeloopingFunctor : (deloopingFunctor C).Full :=
  (deloopingFunctorFullyFaithful C).full

/-- Faithfulness of `Grp.deloopingFunctor C`. -/
instance instFaithfulDeloopingFunctor : (deloopingFunctor C).Faithful :=
  (deloopingFunctorFullyFaithful C).faithful

end Grp

namespace InternalCategory

open _root_.CategoryTheory.InternalCategory

/-- The delooping `delooping G` is isomorphic in `InternalCategory C` to a discrete internal
category `discrete X` if and only if the terminal projection `toUnit G : G ⟶ 𝟙_ C` is an
isomorphism in `C`. -/
theorem isIso_toUnit_iff_nonempty_iso_discrete (G : C) [GrpObj G] :
    IsIso (toUnit G) ↔ ∃ X : C, Nonempty (delooping G ≅ discrete X) := by
  constructor
  · intro hIso
    refine ⟨𝟙_ C, ⟨isoMk (Iso.refl (𝟙_ C)) (@asIso _ _ _ _ (toUnit G) hIso) ?_ ?_ ?_ ?_⟩⟩
    · exact toUnit_unique _ _
    · exact toUnit_unique _ _
    · exact toUnit_unique _ _
    · exact toUnit_unique _ _
  · rintro ⟨X, ⟨e⟩⟩
    let m : G ⟶ X := e.hom.map
    let objIso : 𝟙_ C ≅ X := (objFunctor C).mapIso e
    let morIso : G ≅ X := (morFunctor C).mapIso e
    have hs : m ≫ 𝟙 X = toUnit G ≫ objIso.hom := e.hom.map_src
    have hsrc : m = toUnit G ≫ objIso.hom := by rwa [Category.comp_id] at hs
    have heq : toUnit G = morIso.hom ≫ objIso.inv := by
      change toUnit G = m ≫ objIso.inv
      rw [hsrc, Category.assoc, objIso.hom_inv_id, Category.comp_id]
    rw [heq]
    infer_instance

end InternalCategory

end DeloopingAndInversion

/-! ### Realization of `SingleObj` in `Type u` -/

section SingleObjBridge

universe u

/-- Convert a standard group `H : Type u` `[Group H]` into a bundled group object in `Type u` via
`GrpTypeEquivalenceGrp.inverse`. -/
@[expose]
noncomputable def Grp.ofTypeGroup (H : Type u) [Group H] : Grp (Type u) :=
  GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of H)

/-- Explicit unfolding of `Grp.ofTypeGroup`. -/
lemma Grp.ofTypeGroup_def (H : Type u) [Group H] :
    Grp.ofTypeGroup H = GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of H) := rfl

/-- Underlying carrier of `Grp.ofTypeGroup H` is `H`. -/
@[simp, grind =]
lemma Grp.ofTypeGroup_carrier (H : Type u) [Group H] :
    (Grp.ofTypeGroup H).X = H := rfl

namespace InternalCategory

open _root_.CategoryTheory.InternalCategory

/-- For any group `H : Type u`, the internal delooping of `Grp.ofTypeGroup H` in
`InternalCategory (Type u)` is canonically isomorphic (via group inversion `x ↦ x⁻¹`, reconciling
diagrammatic vs. algebraic composition in `SingleObj`) to
`InternalCategory.ofSmallCategory (AsSmall.{0} (SingleObj H))`. -/
noncomputable def deloopingOfTypeGroupIsoAsSmallSingleObj (H : Type u) [Group H] :
    (Grp.deloopingFunctor (Type u)).obj (Grp.ofTypeGroup H) ≅
      ofSmallCategory (AsSmall.{0} (SingleObj H)) := by
  let starObj : AsSmall.{0} (SingleObj H) := ⟨SingleObj.star H⟩
  let objEquiv : (𝟙_ (Type u)) ≃ AsSmall.{0} (SingleObj H) :=
    { toFun := fun _ ↦ starObj
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun u ↦ PUnit.ext u PUnit.unit
      right_inv := fun ⟨x⟩ ↦ congrArg ULift.up
        (Quiver.SingleObj.ext (x := SingleObj.star H) (y := x)) }
  let morEquiv : (Grp.ofTypeGroup H).X ≃ Arrow (AsSmall.{0} (SingleObj H)) :=
    { toFun := fun g : H ↦ Arrow.mk (X := starObj) (Y := starObj)
        (ULift.up (g⁻¹ : SingleObj.star H ⟶ SingleObj.star H) : starObj ⟶ starObj)
      invFun := fun a ↦ (a.hom.down : H)⁻¹
      left_inv := fun g : H ↦ inv_inv g
      right_inv := fun a ↦ by
        obtain ⟨⟨x⟩, ⟨y⟩, ⟨h⟩, rfl⟩ := Arrow.mk_surjective a
        have hx : x = SingleObj.star H := Quiver.SingleObj.ext
        have hy : y = SingleObj.star H := Quiver.SingleObj.ext
        subst hx hy
        have hinv : (h : H)⁻¹⁻¹ = h := inv_inv (h : H)
        exact congrArg (fun k : H ↦ Arrow.mk (X := starObj) (Y := starObj)
          (ULift.up (k : SingleObj.star H ⟶ SingleObj.star H) : starObj ⟶ starObj)) hinv }
  refine isoMk objEquiv.toIso morEquiv.toIso ?_ ?_ ?_ ?_
  · ext (g : H)
    rfl
  · ext (g : H)
    rfl
  · ext u
    change Arrow.mk (X := starObj) (Y := starObj)
        (ULift.up ((1 : H)⁻¹ : SingleObj.star H ⟶ SingleObj.star H) : starObj ⟶ starObj) =
      Arrow.mk (𝟙 starObj)
    rw [inv_one]
    rfl
  · ext ⟨(g₁ : H), (g₂ : H)⟩
    let p : (Grp.ofTypeGroup H).X ⊗ (Grp.ofTypeGroup H).X := ((g₁, g₂) : H × H)
    let pb := (ofSmallCategory (AsSmall.{0} (SingleObj H))).isPullback
    let m₁ : Arrow (AsSmall.{0} (SingleObj H)) := morEquiv g₁
    let m₂ : Arrow (AsSmall.{0} (SingleObj H)) := morEquiv g₂
    let f₁ : (Grp.ofTypeGroup H).X ⊗ (Grp.ofTypeGroup H).X ⟶
        Arrow (AsSmall.{0} (SingleObj H)) :=
      CartesianMonoidalCategory.fst _ _ ≫ morEquiv.toIso.hom
    let f₂ : (Grp.ofTypeGroup H).X ⊗ (Grp.ofTypeGroup H).X ⟶
        Arrow (AsSmall.{0} (SingleObj H)) :=
      CartesianMonoidalCategory.snd _ _ ≫ morEquiv.toIso.hom
    have hcomm : f₁ ≫ (ofSmallCategory (AsSmall.{0} (SingleObj H))).tgt =
        f₂ ≫ (ofSmallCategory (AsSmall.{0} (SingleObj H))).src := rfl
    let q₀ : (ofSmallCategory (AsSmall.{0} (SingleObj H))).compDom := ⟨(m₁, m₂), rfl⟩
    have hq_eq : pb.lift f₁ f₂ hcomm p = q₀ := by
      apply Subtype.ext
      apply Prod.ext
      · exact congr_hom (CC := fun X ↦ X) (pb.lift_fst f₁ f₂ hcomm) p
      · exact congr_hom (CC := fun X ↦ X) (pb.lift_snd f₁ f₂ hcomm) p
    change morEquiv (g₁ * g₂) =
      (ofSmallCategory (AsSmall.{0} (SingleObj H))).compMor (pb.lift f₁ f₂ hcomm p)
    rw [hq_eq]
    change Arrow.mk (X := starObj) (Y := starObj)
        (ULift.up ((g₁ * g₂)⁻¹ : SingleObj.star H ⟶ SingleObj.star H) : starObj ⟶ starObj) =
      Arrow.mk (m₁.hom ≫ eqToHom rfl ≫ m₂.hom)
    simp only [eqToHom_refl, Category.id_comp, morEquiv, m₁, m₂, mul_inv_rev]
    rfl

/-- For a group `H : Type` in universe `0`, the internal delooping of `Grp.ofTypeGroup H` in
`InternalCategory Type` is canonically isomorphic directly to
`InternalCategory.ofSmallCategory (SingleObj H)`. -/
noncomputable def deloopingOfTypeGroupIsoSingleObj (H : Type) [Group H] :
    (Grp.deloopingFunctor Type).obj (Grp.ofTypeGroup H) ≅
      ofSmallCategory (SingleObj H) := by
  let objEquiv : (𝟙_ Type) ≃ SingleObj H :=
    { toFun := fun _ ↦ SingleObj.star H
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun u ↦ PUnit.ext u PUnit.unit
      right_inv := fun x ↦ Quiver.SingleObj.ext }
  let morEquiv : (Grp.ofTypeGroup H).X ≃ Arrow (SingleObj H) :=
    { toFun := fun g : H ↦ Arrow.mk (X := SingleObj.star H) (Y := SingleObj.star H)
        (g⁻¹ : SingleObj.star H ⟶ SingleObj.star H)
      invFun := fun a ↦ (a.hom : H)⁻¹
      left_inv := fun g : H ↦ inv_inv g
      right_inv := fun a ↦ by
        obtain ⟨x, y, h, rfl⟩ := Arrow.mk_surjective a
        have hx : x = SingleObj.star H := Quiver.SingleObj.ext
        have hy : y = SingleObj.star H := Quiver.SingleObj.ext
        subst hx hy
        have hinv : (h : H)⁻¹⁻¹ = h := inv_inv (h : H)
        exact congrArg (fun k : H ↦ Arrow.mk (X := SingleObj.star H) (Y := SingleObj.star H)
          (k : SingleObj.star H ⟶ SingleObj.star H)) hinv }
  refine isoMk objEquiv.toIso morEquiv.toIso ?_ ?_ ?_ ?_
  · ext (g : H); rfl
  · ext (g : H); rfl
  · ext u
    change Arrow.mk (X := SingleObj.star H) (Y := SingleObj.star H)
        ((1 : H)⁻¹ : SingleObj.star H ⟶ SingleObj.star H) =
      Arrow.mk (𝟙 (SingleObj.star H))
    rw [inv_one]
    rfl
  · ext ⟨(g₁ : H), (g₂ : H)⟩
    let p : (Grp.ofTypeGroup H).X ⊗ (Grp.ofTypeGroup H).X := ((g₁, g₂) : H × H)
    let pb := (ofSmallCategory (SingleObj H)).isPullback
    let m₁ : Arrow (SingleObj H) := morEquiv g₁
    let m₂ : Arrow (SingleObj H) := morEquiv g₂
    let f₁ : (Grp.ofTypeGroup H).X ⊗ (Grp.ofTypeGroup H).X ⟶ Arrow (SingleObj H) :=
      CartesianMonoidalCategory.fst _ _ ≫ morEquiv.toIso.hom
    let f₂ : (Grp.ofTypeGroup H).X ⊗ (Grp.ofTypeGroup H).X ⟶ Arrow (SingleObj H) :=
      CartesianMonoidalCategory.snd _ _ ≫ morEquiv.toIso.hom
    have hcomm : f₁ ≫ (ofSmallCategory (SingleObj H)).tgt =
        f₂ ≫ (ofSmallCategory (SingleObj H)).src := rfl
    let q₀ : (ofSmallCategory (SingleObj H)).compDom := ⟨(m₁, m₂), rfl⟩
    have hq_eq : pb.lift f₁ f₂ hcomm p = q₀ := by
      apply Subtype.ext
      apply Prod.ext
      · exact congr_hom (CC := fun X ↦ X) (pb.lift_fst f₁ f₂ hcomm) p
      · exact congr_hom (CC := fun X ↦ X) (pb.lift_snd f₁ f₂ hcomm) p
    change morEquiv (g₁ * g₂) =
      (ofSmallCategory (SingleObj H)).compMor (pb.lift f₁ f₂ hcomm p)
    rw [hq_eq]
    change Arrow.mk (X := SingleObj.star H) (Y := SingleObj.star H)
        ((g₁ * g₂)⁻¹ : SingleObj.star H ⟶ SingleObj.star H) =
      Arrow.mk (m₁.hom ≫ eqToHom rfl ≫ m₂.hom)
    simp only [eqToHom_refl, Category.id_comp, morEquiv, m₁, m₂, mul_inv_rev]
    rfl

/-- Direct isomorphism `delooping G ≅ ofSmallCategory (SingleObj G)` for any group object
`G : Type` `[GrpObj G]` via the induced group structure `GrpTypeEquivalenceGrp.grpGroup G`. -/
noncomputable def deloopingTypeIsoSingleObj (G : Type) [GrpObj G] :
    delooping G ≅ ofSmallCategory (SingleObj G) :=
  deloopingOfTypeGroupIsoSingleObj G

/-- Over any nontrivial group `H : Type u`, the delooping `(Grp.deloopingFunctor (Type u)).obj
(Grp.ofTypeGroup H)` is not isomorphic to any discrete internal category. -/
theorem not_exists_iso_discrete_delooping_ofTypeGroup (H : Type u) [Group H] [Nontrivial H] :
    ¬ ∃ X : Type u,
      Nonempty ((Grp.deloopingFunctor (Type u)).obj (Grp.ofTypeGroup H) ≅ discrete X) := by
  change ¬ ∃ X : Type u, Nonempty (delooping (Grp.ofTypeGroup H).X ≅ discrete X)
  rw [← isIso_toUnit_iff_nonempty_iso_discrete]
  intro hIso
  have hinj : Function.Injective (toUnit ((Grp.ofTypeGroup H).X)) :=
    (mono_iff_injective _).mp inferInstance
  have hsub : Subsingleton (𝟙_ (Type u)) := by
    rw [types_tensorUnit_def]
    infer_instance
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  exact hxy (hinj (@Subsingleton.elim _ hsub _ _))

end InternalCategory

end SingleObjBridge

/-! ### Right Lifting Property Characterization and Sierpiński Arrow Topos Counterexample -/

section RightLiftingProperty

namespace InternalCategory

section GeneralRLP

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Characterization of the right lifting property of the terminal projection `toUnit X : X ⟶ 𝟙_ C`
with respect to a morphism `m : J ⟶ I`: every morphism `g : J ⟶ X` extends along `m` to some
`gHat : I ⟶ X` with `m ≫ gHat = g`. -/
theorem hasLiftingProperty_toUnit_iff (X : C) {J I : C} (m : J ⟶ I) :
    HasLiftingProperty m (toUnit X) ↔ ∀ g : J ⟶ X, ∃ gHat : I ⟶ X, m ≫ gHat = g := by
  constructor
  · intro _ g
    have sq : CommSq g m (toUnit X) (toUnit I) := ⟨toUnit_unique _ _⟩
    exact ⟨sq.lift, sq.fac_left⟩
  · intro hExt
    refine ⟨fun {g b} sq ↦ ?_⟩
    obtain ⟨gHat, hg⟩ := hExt g
    exact CommSq.HasLift.mk' ⟨gHat, hg, toUnit_unique _ _⟩

/-- Right lifting property characterization for the source projection `(delooping G).src` of a
group object `G`. -/
theorem hasLiftingProperty_delooping_src_iff (G : C) [GrpObj G] {J I : C} (m : J ⟶ I) :
    HasLiftingProperty m (delooping G).src ↔ ∀ g : J ⟶ G, ∃ gHat : I ⟶ G, m ≫ gHat = g :=
  hasLiftingProperty_toUnit_iff G m

/-- Right lifting property characterization for the target projection `(delooping G).tgt` of a
group object `G`. -/
theorem hasLiftingProperty_delooping_tgt_iff (G : C) [GrpObj G] {J I : C} (m : J ⟶ I) :
    HasLiftingProperty m (delooping G).tgt ↔ ∀ g : J ⟶ G, ∃ gHat : I ⟶ G, m ≫ gHat = g :=
  hasLiftingProperty_toUnit_iff G m

end GeneralRLP

section TypePositive

universe u

/-- In `Type u`, every group object `G` satisfies the right lifting property against every
monomorphism `m : J ⟶ I`, extending maps outside `Set.range m` by the identity element `η[G]`. -/
theorem hasLiftingProperty_mono_delooping_src_type (G : Type u) [GrpObj G]
    {J I : Type u} (m : J ⟶ I) [Mono m] :
    HasLiftingProperty m (delooping G).src := by
  classical
  rw [hasLiftingProperty_delooping_src_iff]
  intro g
  have hinj : Function.Injective m := (mono_iff_injective m).mp inferInstance
  refine ⟨↾fun i ↦ if h : ∃ j : J, m j = i then g h.choose else η[G] PUnit.unit, ?_⟩
  ext j
  change (if h : ∃ j' : J, m j' = m j then g h.choose else η[G] PUnit.unit) = g j
  split_ifs with hex
  · exact congrArg g (hinj hex.choose_spec)
  · exact False.elim (hex ⟨j, rfl⟩)

end TypePositive

section SierpinskiCounterexample

/-- Group-valued functor in the Sierpiński arrow topos `Fin 2 ⥤ Type` sending `0` to the trivial
subgroup `{false}` and `1` to the full two-element XOR group `Bool`. -/
@[expose, simps]
def sierpinskiGrpFunctor : Fin 2 ⥤ Type where
  obj i := { b : Bool // i = 0 → b = false }
  map {i j} h := ↾fun x ↦ ⟨x.1, fun hj ↦ x.2 (by have := leOfHom h; omega)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Monoid-object structure on `sierpinskiGrpFunctor` in `Fin 2 ⥤ Type` given pointwise by `false`
and Boolean `Bool.xor`. -/
instance instMonObjSierpinskiGrpFunctor : MonObj sierpinskiGrpFunctor where
  one :=
    { app := fun _ ↦ ↾fun _ ↦ ⟨false, fun _ ↦ rfl⟩
      naturality := fun _ _ _ ↦ rfl }
  mul :=
    { app := fun _ ↦ ↾fun p ↦
        ⟨Bool.xor p.1.1 p.2.1, fun hi ↦ by rw [p.1.2 hi, p.2.2 hi]; rfl⟩
      naturality := fun _ _ _ ↦ rfl }
  one_mul := by
    ext i ⟨_, x⟩
    apply Subtype.ext
    exact Bool.false_xor x.1
  mul_one := by
    ext i ⟨x, _⟩
    apply Subtype.ext
    exact Bool.xor_false x.1
  mul_assoc := by
    ext i ⟨⟨x, y⟩, z⟩
    apply Subtype.ext
    exact Bool.xor_assoc x.1 y.1 z.1

/-- Group-object structure on `sierpinskiGrpFunctor` in `Fin 2 ⥤ Type`, with identity inversion
(since every element of `Bool` has order dividing `2` under `Bool.xor`). -/
instance instGrpObjSierpinskiGrpFunctor : GrpObj sierpinskiGrpFunctor where
  inv := 𝟙 sierpinskiGrpFunctor
  left_inv := by
    ext i x
    apply Subtype.ext
    exact Bool.xor_self x.1
  right_inv := by
    ext i x
    apply Subtype.ext
    exact Bool.xor_self x.1

/-- Subterminal object `J` in `Fin 2 ⥤ Type` that is empty at stage `0` and a singleton at stage
`1`. -/
@[expose, simps]
def sierpinskiSubterminal : Fin 2 ⥤ Type where
  obj i := { _u : Unit // i = 1 }
  map {i j} h := ↾fun u ↦ ⟨(), by have := leOfHom h; have := u.2; omega⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical monomorphism `sierpinskiSubterminal ⟶ 𝟙_ (Fin 2 ⥤ Type)` in `Fin 2 ⥤ Type`. -/
@[expose, simps]
def sierpinskiMono : sierpinskiSubterminal ⟶ 𝟙_ (Fin 2 ⥤ Type) where
  app _ := ↾fun _ ↦ PUnit.unit
  naturality _ _ _ := rfl

/-- `sierpinskiMono` is a monomorphism in `Fin 2 ⥤ Type` because `sierpinskiSubterminal` has at
most one element at each stage. -/
instance instMonoSierpinskiMono : Mono sierpinskiMono where
  right_cancellation f₁ f₂ _ := by
    ext i w
    exact Subtype.ext rfl

/-- Partial section `sierpinskiSubterminal ⟶ sierpinskiGrpFunctor` picking the non-identity element
`true` at stage `1` and vacuously defined at stage `0`. -/
@[expose, simps]
def sierpinskiWitnessMap : sierpinskiSubterminal ⟶ sierpinskiGrpFunctor where
  app i := ↾fun u : { _u : Unit // i = 1 } ↦
    ⟨true, fun hi ↦ absurd (hi.symm.trans u.2) (by decide)⟩
  naturality _ _ _ := by
    ext _
    exact Subtype.ext rfl

/-- `sierpinskiWitnessMap` admits no extension along `sierpinskiMono` to a global section
`𝟙_ (Fin 2 ⥤ Type) ⟶ sierpinskiGrpFunctor`, because any global section must equal `false` at stage
`0` and therefore also at stage `1` by naturality along `0 ≤ 1`. -/
theorem not_exists_lift_sierpinskiWitnessMap :
    ¬ ∃ gHat : 𝟙_ (Fin 2 ⥤ Type) ⟶ sierpinskiGrpFunctor,
      sierpinskiMono ≫ gHat = sierpinskiWitnessMap := by
  rintro ⟨gHat, hcomm⟩
  let pt0 : sierpinskiGrpFunctor.obj 0 := gHat.app 0 PUnit.unit
  have h0 : pt0.1 = false := pt0.2 rfl
  have hnat := congr_hom (gHat.naturality (homOfLE (by decide : (0 : Fin 2) ≤ 1))) PUnit.unit
  rw [types_comp_apply, types_comp_apply] at hnat
  have h01 : (gHat.app 1 PUnit.unit).1 = pt0.1 := by
    have hunit : ((𝟙_ (Fin 2 ⥤ Type)).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) PUnit.unit =
        PUnit.unit := by simp
    rw [hunit] at hnat
    exact congrArg Subtype.val hnat
  have h1 : (gHat.app 1 PUnit.unit).1 = true := by
    let u1 : sierpinskiSubterminal.obj 1 := ⟨(), rfl⟩
    have heval := congr_hom (NatTrans.congr_app hcomm 1) u1
    rw [NatTrans.comp_app, types_comp_apply] at heval
    exact congrArg Subtype.val heval
  rw [h01, h0] at h1
  cases h1

/-- The group object `sierpinskiGrpFunctor` in `Fin 2 ⥤ Type` fails the right lifting property
against the monomorphism `sierpinskiMono`. -/
theorem not_hasLiftingProperty_sierpinskiGrpFunctor :
    ¬ HasLiftingProperty sierpinskiMono (toUnit sierpinskiGrpFunctor) := by
  rw [hasLiftingProperty_toUnit_iff]
  intro hAll
  exact not_exists_lift_sierpinskiWitnessMap (hAll sierpinskiWitnessMap)

/-- Concrete counterexample in `Fin 2 ⥤ Type`: there exist a group object `G` and a monomorphism
`m` in `Fin 2 ⥤ Type` such that `(delooping G).src` does not have the right lifting property with
respect to `m`. -/
theorem exists_grpObj_mono_not_hasLiftingProperty_functor_fin2 :
    ∃ (G : Fin 2 ⥤ Type) (_ : GrpObj G) (J I : Fin 2 ⥤ Type) (m : J ⟶ I),
      Mono m ∧ ¬ HasLiftingProperty m (delooping G).src :=
  ⟨sierpinskiGrpFunctor, inferInstance, sierpinskiSubterminal, 𝟙_ (Fin 2 ⥤ Type),
    sierpinskiMono, inferInstance, not_hasLiftingProperty_sierpinskiGrpFunctor⟩

end SierpinskiCounterexample

end InternalCategory

end RightLiftingProperty

end PaperLib.CategoryTheory
