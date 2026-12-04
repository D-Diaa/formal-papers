module

public import Mathlib.CategoryTheory.Action.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.SingleObj

/-!
# Trivial Categorical Actions, Invariants, and Coinvariants

For an ambient category `V` and a monoid `G`, every object `X : V` carries a canonical trivial
`G`-action `Action.trivial G X` sending every monoid element to `1 : End X`. This module introduces
the `Prop`-valued mixin class `PaperLib.Action.IsTrivial`, promotes object-level trivial actions to
the fully faithful functor `PaperLib.Action.trivialFunctor V G : V ⥤ Action V G`, characterizes its
essential image, records its strict functorial identities and additive/linear/monoidal/braided
structures, and constructs its right and left adjoints—categorical invariants
`PaperLib.Action.invariantsFunctor V G` and categorical coinvariants
`PaperLib.Action.coinvariantsFunctor V G`—over an arbitrary monoid `G`.

Because the single-object category `SingleObj G` is connected
(`PaperLib.CategoryTheory.SingleObj.instIsConnected`), full faithfulness of
`PaperLib.Action.trivialFunctor V G` implies that both the invariants adjunction unit
`𝟭 V ⟶ trivialFunctor V G ⋙ invariantsFunctor V G` and the coinvariants adjunction counit
`trivialFunctor V G ⋙ coinvariantsFunctor V G ⟶ 𝟭 V` are natural isomorphisms. On `Type u`,
categorical invariants identify canonically with fixed points `MulAction.fixedPoints G A.V` for
every monoid `G`, and categorical coinvariants identify canonically with the orbit quotient
`MulAction.orbitRel.Quotient G A.V` for every group `G`.

## Main definitions

* `PaperLib.Action.IsTrivial`, `PaperLib.Action.isoTrivialOfIsTrivial`: trivial-action mixin
  `∀ g, A.ρ g = 1` and canonical isomorphism `A ≅ Action.trivial G A.V`.
* `PaperLib.Action.trivialFunctor`, `PaperLib.Action.trivialFunctorFullyFaithful`,
  `PaperLib.Action.trivialFunctorCompForgetIso`,
  `PaperLib.Action.trivialFunctorCompFunctorIsoConst`,
  `PaperLib.Action.trivialFunctorCoreMonoidal`: the fully faithful trivial-action functor
  `V ⥤ Action V G`, its canonical comparison isomorphisms, and its strong monoidal and braided
  structures.
* `PaperLib.CategoryTheory.SingleObj.instIsConnected`: connectedness of `SingleObj G` for every
  monoid `G`.
* `PaperLib.Action.invariantsFunctor`, `PaperLib.Action.invariantsπ`,
  `PaperLib.Action.invariantsLift`, `PaperLib.Action.invariantsAdjunction`,
  `PaperLib.Action.trivialInvariantsIso`, `PaperLib.Action.invariantsTypeEquivFixedPoints`:
  categorical invariants, limit projection (characterized by `PaperLib.Action.invariantsπ_def`),
  universal lift, right adjunction `trivialFunctor V G ⊣ invariantsFunctor V G`, unit isomorphism,
  and fixed-point bijection on `Type u`.
* `PaperLib.Action.coinvariantsFunctor`, `PaperLib.Action.coinvariantsι`,
  `PaperLib.Action.coinvariantsDesc`, `PaperLib.Action.coinvariantsAdjunction`,
  `PaperLib.Action.trivialCoinvariantsIso`, `PaperLib.Action.coinvariantsTypeEquivOrbitQuotient`:
  categorical coinvariants, colimit coprojection (characterized by
  `PaperLib.Action.coinvariantsι_def`), universal descent, left adjunction
  `coinvariantsFunctor V G ⊣ trivialFunctor V G`, counit isomorphism, and orbit-quotient bijection
  on `Type u`.

## Main results

* `PaperLib.Action.isTrivial_congr`, `PaperLib.Action.isTrivial_iff_nonempty_iso_trivial`,
  `PaperLib.Action.isTrivial_res_iff_of_surjective`, `PaperLib.Action.isTrivial_mapAction_iff`,
  `PaperLib.Action.isTrivial_trivial_intUnits_int`,
  `PaperLib.Action.not_isTrivial_ofMulAction_intUnits_int`: isomorphism invariance, closure under
  restriction, pushforward, and tensor products, and `[Nontrivial]` `ℤˣ`-witnesses.
* `PaperLib.Action.essImage_trivialFunctor`, `PaperLib.Action.trivialFunctor_comp_forget`,
  `PaperLib.Action.trivialFunctor_comp_res`,
  `PaperLib.Action.comp_trivialFunctor_eq_trivialFunctor_comp_mapAction`: essential-image
  characterization and strict functorial identities of `PaperLib.Action.trivialFunctor`.
* `PaperLib.Action.invariantsπ_def`, `PaperLib.Action.invariants_hom_ext`,
  `PaperLib.Action.instMonoInvariantsπ`, `PaperLib.Action.coinvariantsι_def`,
  `PaperLib.Action.coinvariants_hom_ext`, `PaperLib.Action.instEpiCoinvariantsι`: definitional
  limit/colimit characterizations, extensionality, and monic/epic structural maps.

## References

* [S. Mac Lane, *Categories for the Working Mathematician*][maclane-1998] (1998), 2nd edition,
  Graduate Texts in Mathematics 5, Springer-Verlag, New York, doi:10.1007/978-1-4757-4721-8,
  ISBN 978-0-387-98403-2, MR1712872.
* [C. A. Weibel, *An Introduction to Homological Algebra*][weibel_1994] (1994), Cambridge Studies
  in Advanced Mathematics 38, Cambridge University Press, doi:10.1017/cbo9781139644136,
  ISBN 0-521-43500-5.
* [E. Riehl, *Category Theory in Context*][riehl2017] (2017), Dover Publications, ISBN 048680903X.
-/

public section

universe u v w u' v' w'

namespace PaperLib.CategoryTheory.SingleObj

/-- For every monoid `G`, the single-object category `SingleObj G` is inhabited by its unique
object `SingleObj.star G` and has subsingleton object type, hence is connected. -/
scoped instance instIsConnected (G : Type u) [Monoid G] :
    _root_.CategoryTheory.IsConnected (_root_.CategoryTheory.SingleObj G) :=
  inferInstance

end PaperLib.CategoryTheory.SingleObj

namespace PaperLib.Action

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.ConcreteCategory
open _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.Functor.LaxMonoidal _root_.CategoryTheory.Functor.OplaxMonoidal
open _root_.Action

/-! ### Trivial Categorical Actions and Closure Properties -/

section TrivialPredicate

variable {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]

/-- An object `A : Action V G` is *trivial* if every monoid element `g : G` acts as the identity
endomorphism `1 : End A.V`. -/
class IsTrivial (A : _root_.Action V G) : Prop where
  /-- Every monoid element acts as the identity endomorphism of `A.V`. -/
  ρ_eq_one : ∀ g : G, A.ρ g = 1

/-- Characterization of `PaperLib.Action.IsTrivial` by `∀ g : G, A.ρ g = 1`. -/
lemma isTrivial_iff (A : _root_.Action V G) : IsTrivial A ↔ ∀ g : G, A.ρ g = 1 :=
  ⟨fun h ↦ h.ρ_eq_one, fun h ↦ ⟨h⟩⟩

/-- Every monoid element acts as `1 : End A.V` on a trivial action `A`. -/
@[simp, grind =]
lemma ρ_eq_one (A : _root_.Action V G) [IsTrivial A] (g : G) : A.ρ g = 1 :=
  IsTrivial.ρ_eq_one g

/-- On a trivial action `A`, the underlying morphism of `A.ρ g` is `𝟙 A.V`. -/
lemma ρ_asHom (A : _root_.Action V G) [IsTrivial A] (g : G) : (A.ρ g).asHom = 𝟙 A.V := by simp

/-- For every object `X : V`, `Action.trivial G X` carries the trivial `G`-action. -/
instance instIsTrivialTrivial (X : V) : IsTrivial (_root_.Action.trivial G X) where
  ρ_eq_one _ := rfl

/-- Canonical isomorphism `A ≅ Action.trivial G A.V` with identity underlying morphism for any
trivial action `A`. -/
@[expose] def isoTrivialOfIsTrivial (A : _root_.Action V G) [IsTrivial A] :
    A ≅ _root_.Action.trivial G A.V :=
  mkIso (N := _root_.Action.trivial G A.V) (Iso.refl A.V) fun g ↦ by
    rw [ρ_asHom A g]; exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Definitional expansion of `PaperLib.Action.isoTrivialOfIsTrivial A`. -/
lemma isoTrivialOfIsTrivial_def (A : _root_.Action V G) [IsTrivial A] :
    isoTrivialOfIsTrivial A = mkIso (N := _root_.Action.trivial G A.V) (Iso.refl A.V) (fun g ↦ by
      rw [ρ_asHom A g]; exact (Category.id_comp _).trans (Category.comp_id _).symm) := rfl

/-- The forward morphism of `PaperLib.Action.isoTrivialOfIsTrivial A` has underlying morphism
`𝟙 A.V`. -/
@[simp, grind =]
lemma isoTrivialOfIsTrivial_hom_hom (A : _root_.Action V G) [IsTrivial A] :
    (isoTrivialOfIsTrivial A).hom.hom = 𝟙 A.V := rfl

/-- The inverse morphism of `PaperLib.Action.isoTrivialOfIsTrivial A` has underlying morphism
`𝟙 A.V`. -/
@[simp, grind =]
lemma isoTrivialOfIsTrivial_inv_hom (A : _root_.Action V G) [IsTrivial A] :
    (isoTrivialOfIsTrivial A).inv.hom = 𝟙 A.V := rfl

/-- An action `A : Action V G` is trivial if and only if the identity morphism `𝟙 A.V` lifts to an
isomorphism `A ≅ Action.trivial G A.V` in `Action V G`. -/
theorem isTrivial_iff_exists_iso_trivial_hom_eq_id (A : _root_.Action V G) :
    IsTrivial A ↔ ∃ e : A ≅ _root_.Action.trivial G A.V, e.hom.hom = 𝟙 A.V := by
  refine ⟨fun _ ↦ ⟨isoTrivialOfIsTrivial A, rfl⟩, ?_⟩
  rintro ⟨e, he⟩
  refine ⟨fun g ↦ End.ext ?_⟩
  have hcomm : (A.ρ g).asHom ≫ e.hom.hom = e.hom.hom ≫ 𝟙 A.V := e.hom.comm g
  exact (Category.comp_id (A.ρ g).asHom).symm.trans <|
    (congrArg ((A.ρ g).asHom ≫ ·) he.symm).trans <|
    hcomm.trans <| (congrArg (· ≫ 𝟙 A.V) he).trans (Category.id_comp (𝟙 A.V))

/-- Isomorphism invariance of triviality: if `A ≅ B` in `Action V G` and `A` is trivial, then `B`
is trivial. -/
theorem isTrivial_of_iso {A B : _root_.Action V G} (e : A ≅ B) [IsTrivial A] : IsTrivial B where
  ρ_eq_one g := by rw [Iso.conj_ρ e g, ρ_eq_one, map_one]

/-- Isomorphic objects in `Action V G` are simultaneously trivial or non-trivial. -/
theorem isTrivial_congr {A B : _root_.Action V G} (e : A ≅ B) : IsTrivial A ↔ IsTrivial B :=
  ⟨fun _ ↦ isTrivial_of_iso e, fun _ ↦ isTrivial_of_iso e.symm⟩

/-- An action `A : Action V G` is trivial if and only if it is isomorphic in `Action V G` to
`Action.trivial G A.V`. -/
theorem isTrivial_iff_nonempty_iso_trivial (A : _root_.Action V G) :
    IsTrivial A ↔ Nonempty (A ≅ _root_.Action.trivial G A.V) :=
  ⟨fun _ ↦ ⟨isoTrivialOfIsTrivial A⟩, fun ⟨e⟩ ↦ isTrivial_of_iso e.symm⟩

/-- Every action of a subsingleton monoid `G` is trivial. -/
instance instIsTrivialOfSubsingleton [Subsingleton G] (A : _root_.Action V G) : IsTrivial A :=
  ⟨fun g ↦ by rw [Subsingleton.elim g 1, map_one]⟩

end TrivialPredicate

section TrivialClosure

variable {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]

/-- Restricting a trivial `H`-action along any monoid homomorphism `φ : G →* H` produces a trivial
`G`-action. -/
instance instIsTrivialRes {H : Type w'} [Monoid H] (φ : G →* H) (A : _root_.Action V H)
    [IsTrivial A] : IsTrivial ((_root_.Action.res V φ).obj A) :=
  ⟨fun g ↦ ρ_eq_one A (φ g)⟩

/-- Along a surjective monoid homomorphism `φ : G →* H`, `((Action.res V φ).obj A)` is trivial if
and only if `A` is trivial. -/
theorem isTrivial_res_iff_of_surjective {H : Type w'} [Monoid H] {φ : G →* H}
    (hφ : Function.Surjective φ) (A : _root_.Action V H) :
    IsTrivial ((_root_.Action.res V φ).obj A) ↔ IsTrivial A := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨g, rfl⟩ := hφ x
  exact h.ρ_eq_one g

/-- Pushing a trivial `G`-action forward along any functor `F : V ⥤ W` produces a trivial
`G`-action. -/
instance instIsTrivialMapAction {W : Type u'} [Category.{v'} W] (F : V ⥤ W)
    (A : _root_.Action V G) [IsTrivial A] : IsTrivial ((F.mapAction G).obj A) :=
  ⟨fun _ ↦ by ext; simp⟩

/-- Along a faithful functor `F : V ⥤ W`, `((F.mapAction G).obj A)` is trivial if and only if `A`
is trivial. -/
theorem isTrivial_mapAction_iff {W : Type u'} [Category.{v'} W] (F : V ⥤ W) [F.Faithful]
    (A : _root_.Action V G) : IsTrivial ((F.mapAction G).obj A) ↔ IsTrivial A := by
  refine ⟨fun h ↦ ⟨fun g ↦ End.ext <| F.map_injective ?_⟩, fun _ ↦ inferInstance⟩
  simpa using congrArg End.asHom (h.ρ_eq_one g)

/-- When `V` is monoidal, the monoidal unit `𝟙_ (Action V G)` carries the trivial `G`-action. -/
instance instIsTrivialTensorUnit [MonoidalCategory V] : IsTrivial (𝟙_ (_root_.Action V G)) :=
  ⟨fun _ ↦ tensorUnit_ρ⟩

/-- When `V` is monoidal, the tensor product `A ⊗ B` of two trivial `G`-actions is trivial. -/
instance instIsTrivialTensorObj [MonoidalCategory V] (A B : _root_.Action V G)
    [IsTrivial A] [IsTrivial B] : IsTrivial (A ⊗ B) := ⟨fun _ ↦ End.ext (by simp)⟩

end TrivialClosure

section TrivialWitnesses

/-- Positive non-vacuity witness on the nontrivial carrier `ℤ`: `Action.trivial ℤˣ ℤ` is trivial. -/
theorem isTrivial_trivial_intUnits_int : IsTrivial (_root_.Action.trivial ℤˣ (ℤ : Type)) :=
  inferInstance

/-- Negative non-tautology witness on the nontrivial carrier `ℤ`: the multiplicative sign action of
`ℤˣ` on `ℤ` is not trivial because `-1` sends `1` to `-1 ≠ 1`. -/
theorem not_isTrivial_ofMulAction_intUnits_int :
    ¬ IsTrivial (_root_.Action.ofMulAction ℤˣ (ℤ : Type)) := by
  intro h
  have h1 : ((_root_.Action.ofMulAction ℤˣ (ℤ : Type)).ρ (-1 : ℤˣ)) (1 : ℤ) =
      (1 : End (ℤ : Type)) (1 : ℤ) :=
    congrArg (fun e : End (ℤ : Type) ↦ e (1 : ℤ)) (h.ρ_eq_one (-1 : ℤˣ))
  change ((-1 : ℤˣ) • (1 : ℤ)) = (1 : ℤ) at h1
  norm_num at h1

end TrivialWitnesses

/-! ### The Trivial-Action Functor and Its Structural Instances -/

section TrivialFunctor

variable (V : Type u) [Category.{v} V] (G : Type w) [Monoid G]

/-- The *trivial-action functor* `V ⥤ Action V G` equipping each object `X : V` with the constant
monoid homomorphism `g ↦ 𝟙 X` and acting identically on morphisms. -/
@[expose, implicit_reducible]
def trivialFunctor : V ⥤ _root_.Action V G where
  obj X := _root_.Action.trivial G X
  map f := { hom := f, comm := fun _ ↦ (Category.id_comp f).trans (Category.comp_id f).symm }

/-- Definitional expansion of `PaperLib.Action.trivialFunctor V G`. -/
lemma trivialFunctor_def :
    trivialFunctor V G = { obj := fun X ↦ _root_.Action.trivial G X, map := fun f ↦
      { hom := f, comm := fun _ ↦ (Category.id_comp f).trans (Category.comp_id f).symm } } := rfl

/-- On objects, `PaperLib.Action.trivialFunctor V G` sends `X` to `Action.trivial G X`. -/
@[simp, grind =]
lemma trivialFunctor_obj (X : V) : (trivialFunctor V G).obj X = _root_.Action.trivial G X := rfl

/-- On morphisms, `PaperLib.Action.trivialFunctor V G` acts identically on the underlying
morphism. -/
@[simp, grind =]
lemma trivialFunctor_map_hom {X Y : V} (f : X ⟶ Y) : ((trivialFunctor V G).map f).hom = f := rfl

/-- Explicit full-faithfulness structure for `PaperLib.Action.trivialFunctor V G`, sending each
equivariant morphism `Action.trivial G X ⟶ Action.trivial G Y` to its underlying morphism
`X ⟶ Y`. -/
@[expose] def trivialFunctorFullyFaithful : (trivialFunctor V G).FullyFaithful where
  preimage f := f.hom

/-- Definitional expansion of `PaperLib.Action.trivialFunctorFullyFaithful V G`. -/
lemma trivialFunctorFullyFaithful_def :
    trivialFunctorFullyFaithful V G = { preimage := fun f ↦ f.hom } := rfl

/-- The preimage under `PaperLib.Action.trivialFunctorFullyFaithful V G` of `f` is `f.hom`. -/
@[simp, grind =]
lemma trivialFunctorFullyFaithful_preimage {X Y : V}
    (f : _root_.Action.trivial G X ⟶ _root_.Action.trivial G Y) :
    (trivialFunctorFullyFaithful V G).preimage f = f.hom := rfl

/-- `PaperLib.Action.trivialFunctor V G` is faithful. -/
instance instFaithfulTrivialFunctor : (trivialFunctor V G).Faithful :=
  (trivialFunctorFullyFaithful V G).faithful

/-- `PaperLib.Action.trivialFunctor V G` is full. -/
instance instFullTrivialFunctor : (trivialFunctor V G).Full :=
  (trivialFunctorFullyFaithful V G).full

variable {V G} in
/-- The essential image of `PaperLib.Action.trivialFunctor V G` consists precisely of the trivial
actions in `Action V G`. -/
@[simp]
theorem essImage_trivialFunctor (A : _root_.Action V G) :
    (trivialFunctor V G).essImage A ↔ IsTrivial A := by
  refine ⟨fun ⟨X, ⟨e⟩⟩ ↦ ?_, fun _ ↦ ⟨A.V, ⟨(isoTrivialOfIsTrivial A).symm⟩⟩⟩
  have : IsTrivial ((trivialFunctor V G).obj X) := instIsTrivialTrivial X
  exact isTrivial_of_iso e

/-- Forgetting the `G`-action strictly inverts `PaperLib.Action.trivialFunctor V G`:
`trivialFunctor V G ⋙ Action.forget V G = 𝟭 V`. -/
theorem trivialFunctor_comp_forget :
    trivialFunctor V G ⋙ _root_.Action.forget V G = 𝟭 V := rfl

/-- Natural isomorphism `trivialFunctor V G ⋙ Action.forget V G ≅ 𝟭 V` with identity
components. -/
@[expose] def trivialFunctorCompForgetIso :
    trivialFunctor V G ⋙ _root_.Action.forget V G ≅ 𝟭 V := Iso.refl (𝟭 V)

/-- Definitional expansion of `PaperLib.Action.trivialFunctorCompForgetIso V G` as
`Iso.refl (𝟭 V)`. -/
lemma trivialFunctorCompForgetIso_def : trivialFunctorCompForgetIso V G = Iso.refl (𝟭 V) := rfl

/-- The forward component of `PaperLib.Action.trivialFunctorCompForgetIso V G` at `X` is `𝟙 X`. -/
@[simp, grind =]
lemma trivialFunctorCompForgetIso_hom_app (X : V) :
    (trivialFunctorCompForgetIso V G).hom.app X = 𝟙 X := rfl

/-- The inverse component of `PaperLib.Action.trivialFunctorCompForgetIso V G` at `X` is `𝟙 X`. -/
@[simp, grind =]
lemma trivialFunctorCompForgetIso_inv_app (X : V) :
    (trivialFunctorCompForgetIso V G).inv.app X = 𝟙 X := rfl

/-- Restricting trivial `H`-actions along any monoid homomorphism `φ : G →* H` strictly equals
`PaperLib.Action.trivialFunctor V G`. -/
theorem trivialFunctor_comp_res {H : Type w'} [Monoid H] (φ : G →* H) :
    trivialFunctor V H ⋙ _root_.Action.res V φ = trivialFunctor V G := rfl

variable {V G} in
/-- Covariant pushforward along any functor `F : V ⥤ W` commutes strictly with `trivialFunctor`:
`F ⋙ trivialFunctor W G = trivialFunctor V G ⋙ F.mapAction G`. -/
theorem comp_trivialFunctor_eq_trivialFunctor_comp_mapAction
    {W : Type u'} [Category.{v'} W] (F : V ⥤ W) :
    F ⋙ trivialFunctor W G = trivialFunctor V G ⋙ F.mapAction G := by
  have hobj : ∀ X : V,
      (F ⋙ trivialFunctor W G).obj X = (trivialFunctor V G ⋙ F.mapAction G).obj X := by
    intro X
    dsimp [trivialFunctor, _root_.CategoryTheory.Functor.mapAction, _root_.Action.trivial]
    congr 1; ext g; exact (F.map_id X).symm
  refine _root_.CategoryTheory.Functor.ext hobj fun X Y f ↦
    (_root_.Action.forget W G).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  have eX : eqToHom (congrArg (_root_.Action.forget W G).obj (hobj X)) = 𝟙 (F.obj X) :=
    eqToHom_refl (F.obj X) _
  have eY : eqToHom (congrArg (_root_.Action.forget W G).obj (hobj Y).symm) = 𝟙 (F.obj Y) :=
    eqToHom_refl (F.obj Y) _
  rw [eX, eY]; exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Under the functor-category comparison `FunctorCategoryEquivalence.functor`,
`PaperLib.Action.trivialFunctor V G` is naturally isomorphic to the constant-diagram functor
`Functor.const (SingleObj G)`. -/
@[expose] def trivialFunctorCompFunctorIsoConst :
    trivialFunctor V G ⋙ FunctorCategoryEquivalence.functor ≅ Functor.const (SingleObj G) :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents (fun _ ↦ Iso.refl X)
      fun _ ↦ (Category.comp_id (𝟙 X)).trans (Category.id_comp (𝟙 X)).symm)
    fun g ↦ by ext _; exact (Category.comp_id g).trans (Category.id_comp g).symm

/-- The forward component of `PaperLib.Action.trivialFunctorCompFunctorIsoConst V G` at `(X, x)` is
`𝟙 X`. -/
@[simp, grind =]
lemma trivialFunctorCompFunctorIsoConst_hom_app_app (X : V) (x : SingleObj G) :
    ((trivialFunctorCompFunctorIsoConst V G).hom.app X).app x = 𝟙 X := rfl

/-- The inverse component of `PaperLib.Action.trivialFunctorCompFunctorIsoConst V G` at `(X, x)` is
`𝟙 X`. -/
@[simp, grind =]
lemma trivialFunctorCompFunctorIsoConst_inv_app_app (X : V) (x : SingleObj G) :
    ((trivialFunctorCompFunctorIsoConst V G).inv.app X).app x = 𝟙 X := rfl

/-- `PaperLib.Action.trivialFunctor V G` preserves zero morphisms whenever `V` has zero
morphisms. -/
instance instPreservesZeroMorphismsTrivialFunctor [HasZeroMorphisms V] :
    (trivialFunctor V G).PreservesZeroMorphisms := ⟨fun _ _ ↦ by ext; rfl⟩

/-- `PaperLib.Action.trivialFunctor V G` is additive whenever `V` is preadditive. -/
instance instAdditiveTrivialFunctor [Preadditive V] : (trivialFunctor V G).Additive :=
  ⟨by intros; ext; rfl⟩

/-- `PaperLib.Action.trivialFunctor V G` is `R`-linear whenever `V` is `R`-linear over a semiring
`R`. -/
instance instLinearTrivialFunctor {R : Type*} [Semiring R] [Preadditive V] [Linear R V] :
    (trivialFunctor V G).Linear R := ⟨by intros; ext; rfl⟩

end TrivialFunctor

section TrivialFunctorMonoidal

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] (G : Type w) [Monoid G]

/-- Core strong monoidal witness on `PaperLib.Action.trivialFunctor V G` with identity underlying
unit and tensorator morphisms. -/
@[expose] def trivialFunctorCoreMonoidal : (trivialFunctor V G).CoreMonoidal where
  εIso := mkIso (M := 𝟙_ (_root_.Action V G)) (N := _root_.Action.trivial G (𝟙_ V))
    (Iso.refl (𝟙_ V)) fun _ ↦ (Category.id_comp _).trans (Category.comp_id _).symm
  μIso X Y := mkIso
    (M := _root_.Action.trivial G X ⊗ _root_.Action.trivial G Y)
    (N := _root_.Action.trivial G (X ⊗ Y)) (Iso.refl (X ⊗ Y)) fun _ ↦ by
      change (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y) = 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y); simp
  μIso_hom_natural_left f Z := by
    ext; exact (show f ▷ Z ≫ 𝟙 (_ ⊗ Z) = 𝟙 (_ ⊗ Z) ≫ f ▷ Z by simp)
  μIso_hom_natural_right Z f := by
    ext; exact (show Z ◁ f ≫ 𝟙 (Z ⊗ _) = 𝟙 (Z ⊗ _) ≫ Z ◁ f by simp)
  associativity X Y Z := by
    ext
    simp only [comp_hom, whiskerRight_hom, whiskerLeft_hom, associator_hom_hom,
      trivialFunctor_obj, tensorObj_V]
    exact (show 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z) by simp)
  left_unitality X := by
    ext
    simp only [leftUnitor_hom_hom, comp_hom, whiskerRight_hom, trivialFunctor_obj, tensorUnit_V]
    exact (show (λ_ X).hom = 𝟙 (𝟙_ V) ▷ X ≫ 𝟙 (𝟙_ V ⊗ X) ≫ (λ_ X).hom by simp)
  right_unitality X := by
    ext
    simp only [rightUnitor_hom_hom, comp_hom, whiskerLeft_hom, trivialFunctor_obj, tensorUnit_V]
    exact (show (ρ_ X).hom = X ◁ 𝟙 (𝟙_ V) ≫ 𝟙 (X ⊗ 𝟙_ V) ≫ (ρ_ X).hom by simp)

/-- Lax monoidal structure on `PaperLib.Action.trivialFunctor V G` with identity structure
morphisms. -/
instance instLaxMonoidalTrivialFunctor : (trivialFunctor V G).LaxMonoidal :=
  (trivialFunctorCoreMonoidal V G).toLaxMonoidal

/-- Oplax monoidal structure on `PaperLib.Action.trivialFunctor V G` with identity structure
morphisms. -/
instance instOplaxMonoidalTrivialFunctor : (trivialFunctor V G).OplaxMonoidal :=
  (trivialFunctorCoreMonoidal V G).toOplaxMonoidal

/-- Canonical strong monoidal structure on `PaperLib.Action.trivialFunctor V G` with identity
underlying unit and tensorator morphisms in `V`. -/
instance instMonoidalTrivialFunctor : (trivialFunctor V G).Monoidal :=
  (trivialFunctorCoreMonoidal V G).toMonoidal

/-- The lax monoidal unit morphism `ε` of `PaperLib.Action.trivialFunctor V G` has underlying
morphism `𝟙 (𝟙_ V)`. -/
@[simp, grind =]
lemma trivialFunctor_ε_hom : (ε (trivialFunctor V G)).hom = 𝟙 (𝟙_ V) := rfl

/-- The oplax monoidal counit morphism `η` of `PaperLib.Action.trivialFunctor V G` has underlying
morphism `𝟙 (𝟙_ V)`. -/
@[simp, grind =]
lemma trivialFunctor_η_hom : (η (trivialFunctor V G)).hom = 𝟙 (𝟙_ V) := rfl

/-- The lax monoidal tensorator `μ` of `PaperLib.Action.trivialFunctor V G` at `(X, Y)` has
underlying morphism `𝟙 (X ⊗ Y)`. -/
@[simp, grind =]
lemma trivialFunctor_μ_hom (X Y : V) : (μ (trivialFunctor V G) X Y).hom = 𝟙 (X ⊗ Y) := rfl

/-- The oplax monoidal cotensorator `δ` of `PaperLib.Action.trivialFunctor V G` at `(X, Y)` has
underlying morphism `𝟙 (X ⊗ Y)`. -/
@[simp, grind =]
lemma trivialFunctor_δ_hom (X Y : V) : (δ (trivialFunctor V G) X Y).hom = 𝟙 (X ⊗ Y) := rfl

/-- Canonical braided monoidal structure on `PaperLib.Action.trivialFunctor V G` whenever `V` is
braided monoidal. -/
instance instBraidedTrivialFunctor [BraidedCategory V] : (trivialFunctor V G).Braided where
  braided X Y := by
    ext
    simp only [comp_hom, trivialFunctor_μ_hom, trivialFunctor_map_hom, β_hom_hom]
    exact (show 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X) by simp)

end TrivialFunctorMonoidal

/-! ### Categorical Invariants and the Right Adjunction `Triv_G ⊣ (-)^G` -/

section Invariants

/-- When `V` admits limits of shape `SingleObj G`, the *categorical invariants functor*
`Action V G ⥤ V` sends an action `A` to the limit of its diagram `SingleObj G ⥤ V`. -/
@[expose, implicit_reducible]
noncomputable def invariantsFunctor (V : Type u) [Category.{v} V] (G : Type w) [Monoid G]
    [HasLimitsOfShape (SingleObj G) V] : _root_.Action V G ⥤ V :=
  FunctorCategoryEquivalence.functor ⋙ lim

/-- Definitional expansion of `PaperLib.Action.invariantsFunctor V G` as
`FunctorCategoryEquivalence.functor ⋙ lim`. -/
lemma invariantsFunctor_def (V : Type u) [Category.{v} V] (G : Type w) [Monoid G]
    [HasLimitsOfShape (SingleObj G) V] :
    invariantsFunctor V G = FunctorCategoryEquivalence.functor ⋙ lim := rfl

/-- The structural limit projection `(invariantsFunctor V G).obj A ⟶ A.V` at `SingleObj.star G`. -/
@[expose] noncomputable def invariantsπ {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasLimitsOfShape (SingleObj G) V] (A : _root_.Action V G) :
    (invariantsFunctor V G).obj A ⟶ A.V :=
  limit.π (FunctorCategoryEquivalence.functor.obj A) (SingleObj.star G)

/-- Definitional characterization of `PaperLib.Action.invariantsπ A` as the limit cone projection at
`SingleObj.star G`. -/
lemma invariantsπ_def {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasLimitsOfShape (SingleObj G) V] (A : _root_.Action V G) :
    invariantsπ A = limit.π (FunctorCategoryEquivalence.functor.obj A) (SingleObj.star G) := rfl

/-- The structural invariants projection `PaperLib.Action.invariantsπ A` is invariant under every
`g : G`. -/
@[reassoc (attr := simp)]
lemma invariantsπ_ρ {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasLimitsOfShape (SingleObj G) V] (A : _root_.Action V G) (g : G) :
    invariantsπ A ≫ (A.ρ g).asHom = invariantsπ A :=
  limit.w (FunctorCategoryEquivalence.functor.obj A) g

/-- Naturality of `PaperLib.Action.invariantsπ` with respect to morphisms in `Action V G`. -/
@[reassoc (attr := simp)]
lemma invariantsFunctor_map_invariantsπ {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasLimitsOfShape (SingleObj G) V] {A B : _root_.Action V G} (f : A ⟶ B) :
    (invariantsFunctor V G).map f ≫ invariantsπ B = invariantsπ A ≫ f.hom :=
  limMap_π (FunctorCategoryEquivalence.functor.map f) (SingleObj.star G)

/-- Morphisms into `(invariantsFunctor V G).obj A` are determined by postcomposition with the
structural projection `PaperLib.Action.invariantsπ A`. -/
@[ext]
theorem invariants_hom_ext {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasLimitsOfShape (SingleObj G) V] {X : V} {A : _root_.Action V G}
    {u v : X ⟶ (invariantsFunctor V G).obj A}
    (h : u ≫ invariantsπ A = v ≫ invariantsπ A) : u = v :=
  limit.hom_ext fun _ ↦ h

/-- The structural projection `PaperLib.Action.invariantsπ A` is a monomorphism in `V`. -/
instance instMonoInvariantsπ {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasLimitsOfShape (SingleObj G) V] (A : _root_.Action V G) : Mono (invariantsπ A) :=
  ⟨fun _ _ h ↦ invariants_hom_ext h⟩

/-- Universal lift into `(invariantsFunctor V G).obj A` for any morphism `f : X ⟶ A.V` invariant
under every `g : G`. -/
@[expose] noncomputable def invariantsLift {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasLimitsOfShape (SingleObj G) V] {X : V} {A : _root_.Action V G} (f : X ⟶ A.V)
    (hf : ∀ g : G, f ≫ (A.ρ g).asHom = f) : X ⟶ (invariantsFunctor V G).obj A :=
  limit.lift (FunctorCategoryEquivalence.functor.obj A)
    { pt := X
      π := { app := fun _ ↦ f, naturality := fun _ _ g ↦ (Category.id_comp f).trans (hf g).symm } }

/-- Postcomposing `PaperLib.Action.invariantsLift f hf` with `PaperLib.Action.invariantsπ A`
recovers `f`. -/
@[reassoc (attr := simp)]
lemma invariantsLift_invariantsπ {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasLimitsOfShape (SingleObj G) V] {X : V} {A : _root_.Action V G} (f : X ⟶ A.V)
    (hf : ∀ g : G, f ≫ (A.ρ g).asHom = f) :
    invariantsLift f hf ≫ invariantsπ A = f :=
  limit.lift_π _ (SingleObj.star G)

/-- The adjunction `trivialFunctor V G ⊣ invariantsFunctor V G` exhibiting categorical invariants
as right adjoint to the trivial-action functor over any monoid `G`. -/
@[expose] noncomputable def invariantsAdjunction (V : Type u) [Category.{v} V] (G : Type w)
    [Monoid G] [HasLimitsOfShape (SingleObj G) V] :
    trivialFunctor V G ⊣ invariantsFunctor V G where
  unit :=
    { app := fun X ↦ invariantsLift (X := X) (A := _root_.Action.trivial G X) (𝟙 X)
        (fun _ ↦ Category.id_comp (𝟙 X))
      naturality := fun X Y f ↦ invariants_hom_ext <| by
        have hX := invariantsLift_invariantsπ (X := X) (A := _root_.Action.trivial G X) (𝟙 X)
          (fun _ ↦ Category.id_comp (𝟙 X))
        have hY := invariantsLift_invariantsπ (X := Y) (A := _root_.Action.trivial G Y) (𝟙 Y)
          (fun _ ↦ Category.id_comp (𝟙 Y))
        have hmap := invariantsFunctor_map_invariantsπ ((trivialFunctor V G).map f)
        exact (Category.assoc f _ _).trans <| (congrArg (f ≫ ·) hY).trans <|
          ((Category.comp_id f).trans (Category.id_comp f).symm).trans <|
          (congrArg (· ≫ f) hX.symm).trans <| (Category.assoc _ _ f).trans <|
          (congrArg (_ ≫ ·) hmap.symm).trans (Category.assoc _ _ _).symm }
  counit :=
    { app := fun A ↦
        { hom := invariantsπ A
          comm := fun g ↦ (Category.id_comp (invariantsπ A)).trans (invariantsπ_ρ A g).symm }
      naturality := fun A B f ↦ Hom.ext (invariantsFunctor_map_invariantsπ f) }
  left_triangle_components X := Hom.ext <|
    invariantsLift_invariantsπ (X := X) (A := _root_.Action.trivial G X) (𝟙 X)
      (fun _ ↦ Category.id_comp (𝟙 X))
  right_triangle_components A := invariants_hom_ext <| by
    have hA := invariantsLift_invariantsπ (X := (invariantsFunctor V G).obj A)
      (A := _root_.Action.trivial G ((invariantsFunctor V G).obj A))
      (𝟙 ((invariantsFunctor V G).obj A))
      (fun _ ↦ Category.id_comp (𝟙 ((invariantsFunctor V G).obj A)))
    have hmap := invariantsFunctor_map_invariantsπ (V := V) (G := G)
      (f := ({ hom := invariantsπ A
               comm := fun g ↦ (Category.id_comp (invariantsπ A)).trans
                 (invariantsπ_ρ A g).symm } :
        _root_.Action.trivial G ((invariantsFunctor V G).obj A) ⟶ A))
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hmap).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ invariantsπ A) hA).trans <|
      (Category.id_comp (invariantsπ A)).trans (Category.id_comp (invariantsπ A)).symm

section InvariantsAdjunctionAPI

variable {V : Type u} [Category.{v} V] {G : Type w} [Monoid G] [HasLimitsOfShape (SingleObj G) V]

/-- The counit of `PaperLib.Action.invariantsAdjunction V G` at `A` has underlying morphism
`PaperLib.Action.invariantsπ A`. -/
@[simp]
lemma invariantsAdjunction_counit_app_hom (A : _root_.Action V G) :
    ((invariantsAdjunction V G).counit.app A).hom = invariantsπ A := rfl

/-- Postcomposing the unit of `PaperLib.Action.invariantsAdjunction V G` at `X` with `invariantsπ`
yields `𝟙 X`. -/
@[reassoc (attr := simp)]
lemma invariantsAdjunction_unit_app_invariantsπ (X : V) :
    (invariantsAdjunction V G).unit.app X ≫ invariantsπ (_root_.Action.trivial G X) = 𝟙 X :=
  invariantsLift_invariantsπ (X := X) (A := _root_.Action.trivial G X) (𝟙 X)
    (fun _ ↦ Category.id_comp (𝟙 X))

/-- Postcomposing the forward `homEquiv` of `PaperLib.Action.invariantsAdjunction V G` with
`invariantsπ A` recovers `f.hom`. -/
@[reassoc (attr := simp)]
lemma invariantsAdjunction_homEquiv_apply_invariantsπ {X : V} {A : _root_.Action V G}
    (f : _root_.Action.trivial G X ⟶ A) :
    (@DFunLike.coe ((_root_.Action.trivial G X ⟶ A) ≃ (X ⟶ (invariantsFunctor V G).obj A)) _ _ _
      ((invariantsAdjunction V G).homEquiv X A) f) ≫ invariantsπ A = f.hom := by
  change (invariantsAdjunction V G).homEquiv X A f ≫ invariantsπ A = f.hom
  rw [Adjunction.homEquiv_unit, Category.assoc, invariantsFunctor_map_invariantsπ]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ f.hom) (invariantsAdjunction_unit_app_invariantsπ (G := G) X)).trans
      (Category.id_comp (X := X) f.hom))

/-- The underlying morphism of the inverse `homEquiv` of `PaperLib.Action.invariantsAdjunction V G`
applied to `u` is `u ≫ invariantsπ A`. -/
@[simp]
lemma invariantsAdjunction_homEquiv_symm_apply_hom {X : V} {A : _root_.Action V G}
    (u : X ⟶ (invariantsFunctor V G).obj A) :
    ((@Equiv.symm (_root_.Action.trivial G X ⟶ A) (X ⟶ (invariantsFunctor V G).obj A)
      ((invariantsAdjunction V G).homEquiv X A)) u).hom = u ≫ invariantsπ A := by
  change (((invariantsAdjunction V G).homEquiv X A).symm u).hom = u ≫ invariantsπ A
  rw [Adjunction.homEquiv_counit]; rfl

/-- `PaperLib.Action.invariantsFunctor V G` is a right adjoint functor. -/
noncomputable instance instIsRightAdjointInvariantsFunctor :
    (invariantsFunctor V G).IsRightAdjoint := (invariantsAdjunction V G).isRightAdjoint

/-- Because `PaperLib.Action.trivialFunctor V G` is fully faithful, the unit of
`PaperLib.Action.invariantsAdjunction V G` is a natural isomorphism. -/
instance instIsIsoInvariantsAdjunctionUnit : IsIso (invariantsAdjunction V G).unit := inferInstance

variable (V G) in
/-- Natural isomorphism `trivialFunctor V G ⋙ invariantsFunctor V G ≅ 𝟭 V` showing that invariants
of a trivial action recover the underlying object naturally over any monoid `G`. -/
@[expose] noncomputable def trivialInvariantsIso :
    trivialFunctor V G ⋙ invariantsFunctor V G ≅ 𝟭 V :=
  (asIso (invariantsAdjunction V G).unit).symm

/-- The forward component of `PaperLib.Action.trivialInvariantsIso V G` at `X` is
`invariantsπ (Action.trivial G X)`. -/
@[simp]
lemma trivialInvariantsIso_hom_app (X : V) :
    (trivialInvariantsIso V G).hom.app X = invariantsπ (_root_.Action.trivial G X) := by
  have h : (trivialInvariantsIso V G).hom.app X ≫ (invariantsAdjunction V G).unit.app X =
      𝟙 ((invariantsFunctor V G).obj (_root_.Action.trivial G X)) :=
    NatTrans.congr_app (asIso (invariantsAdjunction V G).unit).inv_hom_id X
  exact ((Category.comp_id (X := (invariantsFunctor V G).obj (_root_.Action.trivial G X))
      (Y := X) ((trivialInvariantsIso V G).hom.app X)).symm.trans <|
    (congrArg ((trivialInvariantsIso V G).hom.app X ≫ ·)
      (invariantsAdjunction_unit_app_invariantsπ (V := V) (G := G) X).symm).trans <|
    (Category.assoc ((trivialInvariantsIso V G).hom.app X)
      ((invariantsAdjunction V G).unit.app X)
      (invariantsπ (_root_.Action.trivial G X))).symm.trans <|
    (congrArg (· ≫ invariantsπ (_root_.Action.trivial G X)) h).trans <|
    Category.id_comp (invariantsπ (_root_.Action.trivial G X)))

/-- Postcomposing the inverse component of `PaperLib.Action.trivialInvariantsIso V G` at `X` with
`invariantsπ (Action.trivial G X)` yields `𝟙 X`. -/
@[reassoc (attr := simp)]
lemma trivialInvariantsIso_inv_app_invariantsπ (X : V) :
    (trivialInvariantsIso V G).inv.app X ≫ invariantsπ (_root_.Action.trivial G X) = 𝟙 X :=
  invariantsAdjunction_unit_app_invariantsπ X

end InvariantsAdjunctionAPI

end Invariants

/-! ### Categorical Coinvariants and the Left Adjunction `(-)_G ⊣ Triv_G` -/

section Coinvariants

/-- When `V` admits colimits of shape `SingleObj G`, the *categorical coinvariants functor*
`Action V G ⥤ V` sends an action `A` to the colimit of its diagram `SingleObj G ⥤ V`. -/
@[expose, implicit_reducible]
noncomputable def coinvariantsFunctor (V : Type u) [Category.{v} V] (G : Type w) [Monoid G]
    [HasColimitsOfShape (SingleObj G) V] : _root_.Action V G ⥤ V :=
  FunctorCategoryEquivalence.functor ⋙ colim

/-- Definitional expansion of `PaperLib.Action.coinvariantsFunctor V G` as
`FunctorCategoryEquivalence.functor ⋙ colim`. -/
lemma coinvariantsFunctor_def (V : Type u) [Category.{v} V] (G : Type w) [Monoid G]
    [HasColimitsOfShape (SingleObj G) V] :
    coinvariantsFunctor V G = FunctorCategoryEquivalence.functor ⋙ colim := rfl

/-- The structural colimit coprojection `A.V ⟶ (coinvariantsFunctor V G).obj A` at
`SingleObj.star G`. -/
@[expose] noncomputable def coinvariantsι {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasColimitsOfShape (SingleObj G) V] (A : _root_.Action V G) :
    A.V ⟶ (coinvariantsFunctor V G).obj A :=
  colimit.ι (FunctorCategoryEquivalence.functor.obj A) (SingleObj.star G)

/-- Definitional characterization of `PaperLib.Action.coinvariantsι A` as the colimit cocone
coprojection at `SingleObj.star G`. -/
lemma coinvariantsι_def {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasColimitsOfShape (SingleObj G) V] (A : _root_.Action V G) :
    coinvariantsι A = colimit.ι (FunctorCategoryEquivalence.functor.obj A) (SingleObj.star G) := rfl

/-- The structural coinvariants coprojection `PaperLib.Action.coinvariantsι A` is coinvariant under
every `g : G`. -/
@[reassoc (attr := simp)]
lemma ρ_coinvariantsι {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasColimitsOfShape (SingleObj G) V] (A : _root_.Action V G) (g : G) :
    (A.ρ g).asHom ≫ coinvariantsι A = coinvariantsι A :=
  colimit.w (FunctorCategoryEquivalence.functor.obj A) g

/-- Naturality of `PaperLib.Action.coinvariantsι` with respect to morphisms in `Action V G`. -/
@[reassoc (attr := simp)]
lemma coinvariantsι_coinvariantsFunctor_map {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasColimitsOfShape (SingleObj G) V] {A B : _root_.Action V G} (f : A ⟶ B) :
    coinvariantsι A ≫ (coinvariantsFunctor V G).map f = f.hom ≫ coinvariantsι B :=
  ι_colimMap (FunctorCategoryEquivalence.functor.map f) (SingleObj.star G)

/-- Morphisms out of `(coinvariantsFunctor V G).obj A` are determined by precomposition with the
structural coprojection `PaperLib.Action.coinvariantsι A`. -/
@[ext]
theorem coinvariants_hom_ext {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasColimitsOfShape (SingleObj G) V] {A : _root_.Action V G} {X : V}
    {u v : (coinvariantsFunctor V G).obj A ⟶ X}
    (h : coinvariantsι A ≫ u = coinvariantsι A ≫ v) : u = v :=
  colimit.hom_ext fun _ ↦ h

/-- The structural coprojection `PaperLib.Action.coinvariantsι A` is an epimorphism in `V`. -/
instance instEpiCoinvariantsι {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasColimitsOfShape (SingleObj G) V] (A : _root_.Action V G) : Epi (coinvariantsι A) :=
  ⟨fun _ _ h ↦ coinvariants_hom_ext h⟩

/-- Universal descent out of `(coinvariantsFunctor V G).obj A` for any morphism `f : A.V ⟶ X`
coinvariant under every `g : G`. -/
@[expose] noncomputable def coinvariantsDesc {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasColimitsOfShape (SingleObj G) V] {A : _root_.Action V G} {X : V} (f : A.V ⟶ X)
    (hf : ∀ g : G, (A.ρ g).asHom ≫ f = f) : (coinvariantsFunctor V G).obj A ⟶ X :=
  colimit.desc (FunctorCategoryEquivalence.functor.obj A)
    { pt := X
      ι := { app := fun _ ↦ f, naturality := fun _ _ g ↦ (hf g).trans (Category.comp_id f).symm } }

/-- Precomposing `PaperLib.Action.coinvariantsDesc f hf` with `PaperLib.Action.coinvariantsι A`
recovers `f`. -/
@[reassoc (attr := simp)]
lemma coinvariantsι_coinvariantsDesc {V : Type u} [Category.{v} V] {G : Type w} [Monoid G]
    [HasColimitsOfShape (SingleObj G) V] {A : _root_.Action V G} {X : V} (f : A.V ⟶ X)
    (hf : ∀ g : G, (A.ρ g).asHom ≫ f = f) :
    coinvariantsι A ≫ coinvariantsDesc f hf = f :=
  colimit.ι_desc _ (SingleObj.star G)

/-- The adjunction `coinvariantsFunctor V G ⊣ trivialFunctor V G` exhibiting categorical
coinvariants as left adjoint to the trivial-action functor over any monoid `G`. -/
@[expose] noncomputable def coinvariantsAdjunction (V : Type u) [Category.{v} V] (G : Type w)
    [Monoid G] [HasColimitsOfShape (SingleObj G) V] :
    coinvariantsFunctor V G ⊣ trivialFunctor V G where
  unit :=
    { app := fun A ↦
        { hom := coinvariantsι A
          comm := fun g ↦ (ρ_coinvariantsι A g).trans (Category.comp_id (coinvariantsι A)).symm }
      naturality := fun A B f ↦ Hom.ext (coinvariantsι_coinvariantsFunctor_map f).symm }
  counit :=
    { app := fun X ↦ coinvariantsDesc (A := _root_.Action.trivial G X) (X := X) (𝟙 X)
        (fun _ ↦ Category.comp_id (𝟙 X))
      naturality := fun X Y f ↦ coinvariants_hom_ext <| by
        have hX := coinvariantsι_coinvariantsDesc (A := _root_.Action.trivial G X) (X := X) (𝟙 X)
          (fun _ ↦ Category.comp_id (𝟙 X))
        have hY := coinvariantsι_coinvariantsDesc (A := _root_.Action.trivial G Y) (X := Y) (𝟙 Y)
          (fun _ ↦ Category.comp_id (𝟙 Y))
        have hmap := coinvariantsι_coinvariantsFunctor_map ((trivialFunctor V G).map f)
        exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hmap).trans <|
          (Category.assoc f _ _).trans <| (congrArg (f ≫ ·) hY).trans <|
          ((Category.comp_id f).trans (Category.id_comp f).symm).trans <|
          (congrArg (· ≫ f) hX.symm).trans (Category.assoc _ _ f) }
  left_triangle_components A := coinvariants_hom_ext <| by
    have hA := coinvariantsι_coinvariantsDesc
      (A := _root_.Action.trivial G ((coinvariantsFunctor V G).obj A))
      (X := (coinvariantsFunctor V G).obj A) (𝟙 ((coinvariantsFunctor V G).obj A))
      (fun _ ↦ Category.comp_id (𝟙 ((coinvariantsFunctor V G).obj A)))
    have hmap := coinvariantsι_coinvariantsFunctor_map (V := V) (G := G)
      (f := ({ hom := coinvariantsι A
               comm := fun g ↦ (ρ_coinvariantsι A g).trans
                 (Category.comp_id (coinvariantsι A)).symm } :
        A ⟶ _root_.Action.trivial G ((coinvariantsFunctor V G).obj A)))
    exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hmap).trans <|
      (Category.assoc _ _ _).trans <| (congrArg (coinvariantsι A ≫ ·) hA).trans <|
      (Category.comp_id (coinvariantsι A)).trans (Category.comp_id (coinvariantsι A)).symm
  right_triangle_components X := Hom.ext <|
    coinvariantsι_coinvariantsDesc (A := _root_.Action.trivial G X) (X := X) (𝟙 X)
      (fun _ ↦ Category.comp_id (𝟙 X))

section CoinvariantsAdjunctionAPI

variable {V : Type u} [Category.{v} V] {G : Type w} [Monoid G] [HasColimitsOfShape (SingleObj G) V]

/-- The unit of `PaperLib.Action.coinvariantsAdjunction V G` at `A` has underlying morphism
`PaperLib.Action.coinvariantsι A`. -/
@[simp]
lemma coinvariantsAdjunction_unit_app_hom (A : _root_.Action V G) :
    ((coinvariantsAdjunction V G).unit.app A).hom = coinvariantsι A := rfl

/-- Precomposing the counit of `PaperLib.Action.coinvariantsAdjunction V G` at `X` with
`coinvariantsι` yields `𝟙 X`. -/
@[simp]
lemma coinvariantsι_coinvariantsAdjunction_counit_app (X : V) :
    coinvariantsι (_root_.Action.trivial G X) ≫ (coinvariantsAdjunction V G).counit.app X = 𝟙 X :=
  coinvariantsι_coinvariantsDesc (A := _root_.Action.trivial G X) (X := X) (𝟙 X)
    (fun _ ↦ Category.comp_id (𝟙 X))

/-- The underlying morphism of the forward `homEquiv` of
`PaperLib.Action.coinvariantsAdjunction V G` applied to `u` is `coinvariantsι A ≫ u`. -/
@[simp]
lemma coinvariantsAdjunction_homEquiv_apply_hom {A : _root_.Action V G} {X : V}
    (u : (coinvariantsFunctor V G).obj A ⟶ X) :
    (@DFunLike.coe (((coinvariantsFunctor V G).obj A ⟶ X) ≃ (A ⟶ _root_.Action.trivial G X)) _ _ _
      ((coinvariantsAdjunction V G).homEquiv A X) u).hom = coinvariantsι A ≫ u := by
  change ((coinvariantsAdjunction V G).homEquiv A X u).hom = coinvariantsι A ≫ u
  rw [Adjunction.homEquiv_unit]; rfl

/-- Precomposing the inverse `homEquiv` of `PaperLib.Action.coinvariantsAdjunction V G` with
`coinvariantsι A` recovers `f.hom`. -/
@[reassoc (attr := simp)]
lemma coinvariantsι_coinvariantsAdjunction_homEquiv_symm_apply {A : _root_.Action V G} {X : V}
    (f : A ⟶ _root_.Action.trivial G X) :
    coinvariantsι A ≫
      (@Equiv.symm ((coinvariantsFunctor V G).obj A ⟶ X) (A ⟶ _root_.Action.trivial G X)
        ((coinvariantsAdjunction V G).homEquiv A X)) f = f.hom := by
  change coinvariantsι A ≫ ((coinvariantsAdjunction V G).homEquiv A X).symm f = f.hom
  rw [Adjunction.homEquiv_counit, coinvariantsι_coinvariantsFunctor_map_assoc]
  exact (congrArg (f.hom ≫ ·) (coinvariantsι_coinvariantsAdjunction_counit_app (G := G) X)).trans
    (Category.comp_id (Y := X) f.hom)

/-- `PaperLib.Action.coinvariantsFunctor V G` is a left adjoint functor. -/
noncomputable instance instIsLeftAdjointCoinvariantsFunctor :
    (coinvariantsFunctor V G).IsLeftAdjoint := (coinvariantsAdjunction V G).isLeftAdjoint

/-- Because `PaperLib.Action.trivialFunctor V G` is fully faithful, the counit of
`PaperLib.Action.coinvariantsAdjunction V G` is a natural isomorphism. -/
instance instIsIsoCoinvariantsAdjunctionCounit :
    IsIso (coinvariantsAdjunction V G).counit := inferInstance

variable (V G) in
/-- Natural isomorphism `trivialFunctor V G ⋙ coinvariantsFunctor V G ≅ 𝟭 V` showing that
coinvariants of a trivial action recover the underlying object naturally over any monoid `G`. -/
@[expose] noncomputable def trivialCoinvariantsIso :
    trivialFunctor V G ⋙ coinvariantsFunctor V G ≅ 𝟭 V :=
  asIso (coinvariantsAdjunction V G).counit

/-- Precomposing the forward component of `PaperLib.Action.trivialCoinvariantsIso V G` at `X` with
`coinvariantsι (Action.trivial G X)` yields `𝟙 X`. -/
@[simp]
lemma coinvariantsι_trivialCoinvariantsIso_hom_app (X : V) :
    coinvariantsι (_root_.Action.trivial G X) ≫ (trivialCoinvariantsIso V G).hom.app X = 𝟙 X :=
  coinvariantsι_coinvariantsAdjunction_counit_app X

/-- The inverse component of `PaperLib.Action.trivialCoinvariantsIso V G` at `X` is
`coinvariantsι (Action.trivial G X)`. -/
@[simp]
lemma trivialCoinvariantsIso_inv_app (X : V) :
    (trivialCoinvariantsIso V G).inv.app X = coinvariantsι (_root_.Action.trivial G X) := by
  have h : (coinvariantsAdjunction V G).counit.app X ≫ (trivialCoinvariantsIso V G).inv.app X =
      𝟙 ((coinvariantsFunctor V G).obj (_root_.Action.trivial G X)) :=
    NatTrans.congr_app (asIso (coinvariantsAdjunction V G).counit).hom_inv_id X
  exact ((Category.id_comp (X := X) (Y := (coinvariantsFunctor V G).obj (_root_.Action.trivial G X))
      ((trivialCoinvariantsIso V G).inv.app X)).symm.trans <|
    (congrArg (· ≫ (trivialCoinvariantsIso V G).inv.app X)
      (coinvariantsι_coinvariantsAdjunction_counit_app (V := V) (G := G) X).symm).trans <|
    (Category.assoc (coinvariantsι (_root_.Action.trivial G X))
      ((coinvariantsAdjunction V G).counit.app X)
      ((trivialCoinvariantsIso V G).inv.app X)).trans <|
    (congrArg (coinvariantsι (_root_.Action.trivial G X) ≫ ·) h).trans <|
    Category.comp_id (coinvariantsι (_root_.Action.trivial G X)))

end CoinvariantsAdjunctionAPI

end Coinvariants

/-! ### Concrete Identifications on `Type u`: Fixed Points and Orbit Quotients -/

section ConcreteTypes

/-- Expose `Action.instMulAction` directly on the underlying type `A.V` of any `G`-set
`A : Action (Type u) G` to support `MulAction` constructions such as `MulAction.fixedPoints` and
`MulAction.orbitRel.Quotient`. -/
scoped instance instMulActionType {G : Type w} [Monoid G] (A : _root_.Action (Type u) G) :
    MulAction G A.V :=
  _root_.Action.instMulAction A

/-- For any monoid `G` and left `G`-set `A : Action (Type u) G`, categorical invariants
`(invariantsFunctor (Type u) G).obj A` are canonically in bijection with the fixed-point set
`MulAction.fixedPoints G A.V` via `Limits.SingleObj.Types.limitEquivFixedPoints`. -/
@[expose] noncomputable def invariantsTypeEquivFixedPoints {G : Type u} [Monoid G]
    (A : _root_.Action (Type u) G) :
    (invariantsFunctor (Type u) G).obj A ≃ MulAction.fixedPoints G A.V :=
  Limits.SingleObj.Types.limitEquivFixedPoints (FunctorCategoryEquivalence.functor.obj A)

/-- The underlying element in `A.V` of `PaperLib.Action.invariantsTypeEquivFixedPoints A x` is
`PaperLib.Action.invariantsπ A x`. -/
@[simp]
lemma invariantsTypeEquivFixedPoints_apply_coe {G : Type u} [Monoid G]
    (A : _root_.Action (Type u) G) (x : (invariantsFunctor (Type u) G).obj A) :
    ((invariantsTypeEquivFixedPoints A x : MulAction.fixedPoints G A.V) : A.V) =
      invariantsπ A x := rfl

/-- Applying `PaperLib.Action.invariantsπ A` to
`(PaperLib.Action.invariantsTypeEquivFixedPoints A).symm x` recovers `x.1`. -/
@[simp]
lemma invariantsπ_invariantsTypeEquivFixedPoints_symm {G : Type u} [Monoid G]
    (A : _root_.Action (Type u) G) (x : MulAction.fixedPoints G A.V) :
    invariantsπ A ((invariantsTypeEquivFixedPoints A).symm x) = x.1 :=
  Types.limitEquivSections_symm_apply (FunctorCategoryEquivalence.functor.obj A)
    ⟨fun _ ↦ x.1, fun g ↦ x.2 g⟩ (SingleObj.star G)

/-- For any group `G` and left `G`-set `A : Action (Type u) G`, categorical coinvariants
`(coinvariantsFunctor (Type u) G).obj A` are canonically in bijection with the orbit quotient
`MulAction.orbitRel.Quotient G A.V` via `Limits.SingleObj.Types.colimitEquivQuotient`. -/
@[expose] noncomputable def coinvariantsTypeEquivOrbitQuotient {G : Type u} [Group G]
    (A : _root_.Action (Type u) G) :
    (coinvariantsFunctor (Type u) G).obj A ≃ MulAction.orbitRel.Quotient G A.V :=
  Limits.SingleObj.Types.colimitEquivQuotient (FunctorCategoryEquivalence.functor.obj A)

/-- Evaluating `PaperLib.Action.coinvariantsTypeEquivOrbitQuotient A` on
`PaperLib.Action.coinvariantsι A x` yields the orbit class of `x`. -/
@[simp]
lemma coinvariantsTypeEquivOrbitQuotient_coinvariantsι {G : Type u} [Group G]
    (A : _root_.Action (Type u) G) (x : A.V) :
    coinvariantsTypeEquivOrbitQuotient A (coinvariantsι A x) =
      Quotient.mk' (s := MulAction.orbitRel G A.V) x :=
  congrArg
    (SingleObj.colimitTypeRelEquivOrbitRelQuotient (FunctorCategoryEquivalence.functor.obj A))
    (Types.colimitEquivColimitType_apply (FunctorCategoryEquivalence.functor.obj A)
      (SingleObj.star G) x)

/-- The inverse of `PaperLib.Action.coinvariantsTypeEquivOrbitQuotient A` sends the orbit class of
`x` to `PaperLib.Action.coinvariantsι A x`. -/
@[simp]
lemma coinvariantsTypeEquivOrbitQuotient_symm_mk {G : Type u} [Group G]
    (A : _root_.Action (Type u) G) (x : A.V) : (coinvariantsTypeEquivOrbitQuotient A).symm
      (Quotient.mk' (s := MulAction.orbitRel G A.V) x) = coinvariantsι A x :=
  Types.colimitEquivColimitType_symm_apply (FunctorCategoryEquivalence.functor.obj A)
    (SingleObj.star G) x

end ConcreteTypes

end PaperLib.Action
