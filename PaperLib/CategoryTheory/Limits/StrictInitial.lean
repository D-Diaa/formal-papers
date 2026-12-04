module

public import TauCeti.CategoryTheory.Comma.Over.StrictInitial
public import TauCeti.CategoryTheory.Limits.Replete

import Mathlib.CategoryTheory.Extensive
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.CategoryTheory.Comma.Over.Replete

/-!
# Slice Characterization and Inheritance of Strict Initial and Strict Terminal Objects

This module establishes the slice and coslice characterizations of strict initial and strict
terminal objects, proves inheritance of `HasStrictInitialObjects` and `HasStrictTerminalObjects`
across comma, costructured/structured arrow, slice, and coslice categories, establishes
base-change preservation of initial objects in slice categories, and exhibits positive, negative,
and boundary witnesses showing the sharpness of each hypothesis.

## Main definitions

* `PaperLib.CategoryTheory.Over.uniqueHomOfIsInitial`,
  `PaperLib.CategoryTheory.Over.isInitialOfIsInitial`,
  `PaperLib.CategoryTheory.Over.isoOfIsInitial`,
  `PaperLib.CategoryTheory.Over.isInitialOfIsInitialLeft`,
  `PaperLib.CategoryTheory.Over.isInitialMkOfIsInitial`,
  `PaperLib.CategoryTheory.Over.isInitialLeftOfIsInitial`,
  `PaperLib.CategoryTheory.Over.isInitialEquivIsInitialLeft`,
  `PaperLib.CategoryTheory.Over.isInitialPullbackObj`: initiality, hom-uniqueness, canonical
  isomorphisms, and base-change preservation in `Over` (complementing
  `CategoryTheory.Over.isTerminalOfIsInitial`).
* `PaperLib.CategoryTheory.Under.isInitialOfIsTerminal`,
  `PaperLib.CategoryTheory.Under.isTerminalOfIsTerminal`,
  `PaperLib.CategoryTheory.Under.uniqueHomOfIsTerminal`,
  `PaperLib.CategoryTheory.Under.isoOfIsTerminal`,
  `PaperLib.CategoryTheory.Under.isTerminalOfIsTerminalRight`,
  `PaperLib.CategoryTheory.Under.isTerminalMkOfIsTerminal`,
  `PaperLib.CategoryTheory.Under.isTerminalRightOfIsTerminal`,
  `PaperLib.CategoryTheory.Under.isTerminalEquivIsTerminalRight`,
  `PaperLib.CategoryTheory.Under.isTerminalPushoutObj`: dual coslice constructors and cobase-change
  preservation in `Under`.
* `PaperLib.CategoryTheory.Comma.initialMk`, `PaperLib.CategoryTheory.Comma.isInitialInitialMk`,
  `PaperLib.CategoryTheory.Comma.terminalMk`, `PaperLib.CategoryTheory.Comma.isTerminalTerminalMk`,
  `PaperLib.CategoryTheory.CostructuredArrow.isInitialMk`,
  `PaperLib.CategoryTheory.StructuredArrow.isTerminalMk`: initial and terminal objects in comma,
  costructured arrow, and structured arrow categories, together with inherited `HasInitial`,
  `HasTerminal`, `HasStrictInitialObjects`, `HasStrictTerminalObjects`,
  `PaperLib.CategoryTheory.Over.preservesColimitEmptyPullback`, and
  `PaperLib.CategoryTheory.Under.preservesLimitEmptyPushout` instances.

## Main results

* `PaperLib.CategoryTheory.hasStrictInitialObjects_iff_forall_isInitial_isTerminal_over`,
  `PaperLib.CategoryTheory.hasStrictInitialObjects_iff_forall_isInitial_isInitial_over`,
  `PaperLib.CategoryTheory.hasStrictInitialObjects_iff_forall_isInitial_equiv_punit`,
  `PaperLib.CategoryTheory.hasStrictInitialObjects_over_tfae` (and chosen-initial variants
  `PaperLib.CategoryTheory.hasStrictInitialObjects_iff_forall_isTerminal_over_initial`,
  `PaperLib.CategoryTheory.hasStrictInitialObjects_iff_forall_isInitial_over_initial`,
  `PaperLib.CategoryTheory.hasStrictInitialObjects_iff_nonempty_over_initial_equiv_punit`,
  `PaperLib.CategoryTheory.hasStrictInitialObjects_over_initial_tfae`): slice characterizations of
  `HasStrictInitialObjects C`.
* `PaperLib.CategoryTheory.hasStrictTerminalObjects_iff_forall_isTerminal_isInitial_under`,
  `PaperLib.CategoryTheory.hasStrictTerminalObjects_iff_forall_isTerminal_isTerminal_under`,
  `PaperLib.CategoryTheory.hasStrictTerminalObjects_iff_forall_isTerminal_equiv_punit`,
  `PaperLib.CategoryTheory.hasStrictTerminalObjects_under_tfae` (and chosen-terminal variants
  `PaperLib.CategoryTheory.hasStrictTerminalObjects_iff_forall_isInitial_under_terminal`,
  `PaperLib.CategoryTheory.hasStrictTerminalObjects_iff_forall_isTerminal_under_terminal`,
  `PaperLib.CategoryTheory.hasStrictTerminalObjects_iff_nonempty_under_terminal_equiv_punit`,
  `PaperLib.CategoryTheory.hasStrictTerminalObjects_under_terminal_tfae`): dual coslice
  characterizations of `HasStrictTerminalObjects C`.
* `PaperLib.CategoryTheory.Comma.hasStrictInitialObjects_of_isInitial`,
  `PaperLib.CategoryTheory.Comma.hasStrictTerminalObjects_of_isTerminal`,
  `PaperLib.CategoryTheory.CostructuredArrow.hasStrictInitialObjects_of_isInitial`,
  `PaperLib.CategoryTheory.StructuredArrow.hasStrictTerminalObjects_of_isTerminal`,
  `PaperLib.CategoryTheory.Over.hasStrictInitialObjects_of_isInitial`,
  `PaperLib.CategoryTheory.Under.hasStrictTerminalObjects_of_isTerminal`: inheritance of strict
  initial and strict terminal objects.
* `PaperLib.CategoryTheory.hasStrictInitialObjects_over_int`,
  `PaperLib.CategoryTheory.preservesColimit_empty_over_pullback_int`,
  `PaperLib.CategoryTheory.isReplete_and_hasStrictInitialObjects_over_int`,
  `PaperLib.CategoryTheory.hasInitial_under_int`,
  `PaperLib.CategoryTheory.not_hasStrictInitialObjects_under_int`,
  `PaperLib.CategoryTheory.hasInitial_and_not_hasStrictInitialObjects_under_int`,
  `PaperLib.CategoryTheory.exists_hasStrictInitialObjects_not_hasStrictInitialObjects_over`:
  positive, negative, and three-object boundary witnesses.

## References

* Peter T. Johnstone, *Sketches of an Elephant: A Topos Theory Compendium*, Vol. 1, Oxford
  University Press, 2002, ISBN 978-0-19-853425-9, doi:10.1093/oso/9780198515982.001.0001.
* Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Encyclopedia of Mathematics and its Applications, Vol. 50, Cambridge University Press, 1994,
  ISBN 0-521-44178-1, doi:10.1017/cbo9780511525858.
* Aurelio Carboni, Stephen Lack, and R. F. C. Walters, *Introduction to extensive and distributive
  categories*, Journal of Pure and Applied Algebra (1993),
  doi:10.1016/0022-4049(93)90035-r.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory Limits

universe v v₁ v₂ v₃ u u₁ u₂ u₃

/-! ### Internal categorical helpers -/

private lemma hasStrictInitialObjects_of_isInitial_is_strict {D : Type u} [Category.{v} D]
    {I₀ : D} (hI₀ : IsInitial I₀) (h : ∀ {Z : D} (f : Z ⟶ I₀), IsIso f) :
    HasStrictInitialObjects D where
  out φ hI := by
    have := h (φ ≫ hI.to I₀)
    have : IsIso (hI.to I₀) := (hI.uniqueUpToIso hI₀).isIso_hom
    exact IsIso.of_isIso_comp_right φ (hI.to I₀)

private lemma hasStrictTerminalObjects_of_isTerminal_is_strict {D : Type u} [Category.{v} D]
    {T₀ : D} (hT₀ : IsTerminal T₀) (h : ∀ {Z : D} (f : T₀ ⟶ Z), IsIso f) :
    HasStrictTerminalObjects D where
  out φ hT := by
    have := h (hT.from T₀ ≫ φ)
    have : IsIso (hT.from T₀) := (hT₀.uniqueUpToIso hT).isIso_hom
    exact IsIso.of_isIso_comp_left (hT.from T₀) φ

private noncomputable def isTerminalOfEquivPUnit {D : Type u} [Category.{v} D]
    (e : D ≌ Discrete PUnit.{1}) (A : D) : IsTerminal A :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ e.fullyFaithfulFunctor.homEquiv.symm (Discrete.eqToHom (Subsingleton.elim _ _)))
    (fun _ _ ↦ e.fullyFaithfulFunctor.homEquiv.injective (Subsingleton.elim _ _))

private lemma isIso_of_isTerminal_over_mk {C : Type u} [Category.{v} C] {I X : C} (f : X ⟶ I)
    (hf : IsTerminal (Over.mk f)) : IsIso f := by
  let e : Over.mk f ≅ Over.mk (𝟙 I) := hf.uniqueUpToIso Over.mkIdTerminal
  have hleft : e.hom.left = f := by simpa using Over.w e.hom
  rw [← hleft]
  infer_instance

private lemma isIso_of_isInitial_over_mk {C : Type u} [Category.{v} C] {I X : C} (f : X ⟶ I)
    (hf : IsInitial (Over.mk f)) (hid : IsInitial (Over.mk (𝟙 I))) : IsIso f := by
  let e : Over.mk f ≅ Over.mk (𝟙 I) := hf.uniqueUpToIso hid
  have hleft : e.hom.left = f := by simpa using Over.w e.hom
  rw [← hleft]
  infer_instance

private lemma isIso_of_isInitial_under_mk {C : Type u} [Category.{v} C] {T X : C} (f : T ⟶ X)
    (hf : IsInitial (Under.mk f)) : IsIso f := by
  let e : Under.mk (𝟙 T) ≅ Under.mk f := Under.mkIdInitial.uniqueUpToIso hf
  have hright : e.hom.right = f := by simpa using Under.w e.hom
  have : IsIso e.hom.right := (Under.forget T).map_isIso e.hom
  rwa [hright] at this

private lemma isIso_of_isTerminal_under_mk {C : Type u} [Category.{v} C] {T X : C} (f : T ⟶ X)
    (hf : IsTerminal (Under.mk f)) (hid : IsTerminal (Under.mk (𝟙 T))) : IsIso f := by
  let e : Under.mk (𝟙 T) ≅ Under.mk f := hid.uniqueUpToIso hf
  have hright : e.hom.right = f := by simpa using Under.w e.hom
  have : IsIso e.hom.right := (Under.forget T).map_isIso e.hom
  rwa [hright] at this

/-! ### Slice characterizations of strict initial objects -/

namespace Over

section StrictInitialSlice

variable {C : Type u} [Category.{v} C] [HasStrictInitialObjects C] {I : C}

/-- If `C` has strict initial objects and `I` is initial, every hom-type in `Over I` has a unique
inhabitant. -/
@[expose, instance_reducible]
noncomputable def uniqueHomOfIsInitial (hI : IsInitial I) (A B : Over I) : Unique (A ⟶ B) where
  default := (_root_.CategoryTheory.Over.isTerminalOfIsInitial hI B).from A
  uniq f := (_root_.CategoryTheory.Over.isTerminalOfIsInitial hI B).hom_ext f _

/-- The unique inhabitant of `Over.uniqueHomOfIsInitial hI A B` is
`(Over.isTerminalOfIsInitial hI B).from A`. -/
@[simp]
theorem uniqueHomOfIsInitial_default (hI : IsInitial I) (A B : Over I) :
    (uniqueHomOfIsInitial hI A B).default =
      (_root_.CategoryTheory.Over.isTerminalOfIsInitial hI B).from A :=
  rfl

/-- If `C` has strict initial objects and `I` is initial, every hom-type in `Over I` is a
subsingleton. -/
theorem subsingleton_hom_of_isInitial (hI : IsInitial I) (A B : Over I) :
    Subsingleton (A ⟶ B) :=
  (uniqueHomOfIsInitial hI A B).instSubsingleton

/-- If `C` has strict initial objects and `I` is initial, every object of `Over I` is initial. -/
noncomputable def isInitialOfIsInitial (hI : IsInitial I) (A : Over I) : IsInitial A :=
  IsInitial.ofUniqueHom
    (fun B ↦ (_root_.CategoryTheory.Over.isTerminalOfIsInitial hI B).from A)
    (fun B f ↦ (_root_.CategoryTheory.Over.isTerminalOfIsInitial hI B).hom_ext f _)

/-- The unique morphism out of `Over.isInitialOfIsInitial hI A` into `B` agrees with
`(Over.isTerminalOfIsInitial hI B).from A`. -/
@[simp, grind =]
theorem isInitialOfIsInitial_to (hI : IsInitial I) (A B : Over I) :
    (isInitialOfIsInitial hI A).to B =
      (_root_.CategoryTheory.Over.isTerminalOfIsInitial hI B).from A :=
  (_root_.CategoryTheory.Over.isTerminalOfIsInitial hI B).hom_ext _ _

/-- If `C` has strict initial objects and `I` is initial, any two objects of `Over I` are
canonically isomorphic. -/
@[expose]
noncomputable def isoOfIsInitial (hI : IsInitial I) (A B : Over I) : A ≅ B :=
  (_root_.CategoryTheory.Over.isTerminalOfIsInitial hI A).uniqueUpToIso
    (_root_.CategoryTheory.Over.isTerminalOfIsInitial hI B)

/-- Definitional unfolding of `Over.isoOfIsInitial hI A B` via `IsTerminal.uniqueUpToIso`. -/
theorem isoOfIsInitial_def (hI : IsInitial I) (A B : Over I) :
    isoOfIsInitial hI A B =
      (_root_.CategoryTheory.Over.isTerminalOfIsInitial hI A).uniqueUpToIso
        (_root_.CategoryTheory.Over.isTerminalOfIsInitial hI B) :=
  rfl

/-- The canonical isomorphism `Over.isoOfIsInitial hI A A` is `Iso.refl A`. -/
@[simp, grind =]
theorem isoOfIsInitial_refl (hI : IsInitial I) (A : Over I) :
    isoOfIsInitial hI A A = Iso.refl A := by
  have := subsingleton_hom_of_isInitial hI A A
  exact Iso.ext (Subsingleton.elim _ _)

/-- Inverting `Over.isoOfIsInitial hI A B` yields `Over.isoOfIsInitial hI B A`. -/
@[simp, grind =]
theorem isoOfIsInitial_symm (hI : IsInitial I) (A B : Over I) :
    (isoOfIsInitial hI A B).symm = isoOfIsInitial hI B A :=
  rfl

/-- Composing `Over.isoOfIsInitial hI A B` with `Over.isoOfIsInitial hI B D` yields
`Over.isoOfIsInitial hI A D`. -/
@[simp, grind =]
theorem isoOfIsInitial_trans (hI : IsInitial I) (A B D : Over I) :
    isoOfIsInitial hI A B ≪≫ isoOfIsInitial hI B D = isoOfIsInitial hI A D := by
  have := subsingleton_hom_of_isInitial hI A D
  exact Iso.ext (Subsingleton.elim _ _)

end StrictInitialSlice

end Over

section HasStrictInitialObjectsIff

variable {C : Type u} [Category.{v} C]

/-- A category `C` has strict initial objects if and only if for every initial object `I : C`,
every object of the slice category `Over I` is terminal. -/
theorem hasStrictInitialObjects_iff_forall_isInitial_isTerminal_over :
    HasStrictInitialObjects C ↔
      ∀ ⦃I : C⦄, IsInitial I → ∀ A : Over I, Nonempty (IsTerminal A) :=
  ⟨fun _ _ hI A ↦ ⟨_root_.CategoryTheory.Over.isTerminalOfIsInitial hI A⟩, fun h ↦
    ⟨fun f hI ↦
      let ⟨hf⟩ := h hI (_root_.CategoryTheory.Over.mk f)
      isIso_of_isTerminal_over_mk f hf⟩⟩

/-- A category `C` has strict initial objects if and only if for every initial object `I : C`,
every object of the slice category `Over I` is initial. -/
theorem hasStrictInitialObjects_iff_forall_isInitial_isInitial_over :
    HasStrictInitialObjects C ↔
      ∀ ⦃I : C⦄, IsInitial I → ∀ A : Over I, Nonempty (IsInitial A) :=
  ⟨fun _ _ hI A ↦ ⟨Over.isInitialOfIsInitial hI A⟩, fun h ↦
    ⟨fun f hI ↦
      let ⟨hf⟩ := h hI (_root_.CategoryTheory.Over.mk f)
      let ⟨hid⟩ := h hI (_root_.CategoryTheory.Over.mk (𝟙 _))
      isIso_of_isInitial_over_mk f hf hid⟩⟩

/-- A category `C` has strict initial objects if and only if for every initial object `I : C`,
the slice category `Over I` is equivalent to `Discrete PUnit.{1}`. -/
theorem hasStrictInitialObjects_iff_forall_isInitial_equiv_punit :
    HasStrictInitialObjects C ↔
      ∀ ⦃I : C⦄, IsInitial I → Nonempty (Over I ≌ Discrete PUnit.{1}) := by
  refine ⟨fun _ I hI ↦ ⟨overEquivOfIsInitial.{0} I hI⟩, fun h ↦ ?_⟩
  rw [hasStrictInitialObjects_iff_forall_isInitial_isTerminal_over]
  intro I hI A
  obtain ⟨e⟩ := h hI
  exact ⟨isTerminalOfEquivPUnit e A⟩

variable (C) in
/-- Unconditional slice characterizations of `HasStrictInitialObjects C` (without assuming
`HasInitial C`): `HasStrictInitialObjects C` is equivalent to terminality, initiality, and
`Over I ≌ Discrete PUnit.{1}` for every initial `I : C`. -/
theorem hasStrictInitialObjects_over_tfae :
    List.TFAE
      [HasStrictInitialObjects C,
        ∀ ⦃I : C⦄, IsInitial I → ∀ A : Over I, Nonempty (IsTerminal A),
        ∀ ⦃I : C⦄, IsInitial I → ∀ A : Over I, Nonempty (IsInitial A),
        ∀ ⦃I : C⦄, IsInitial I → Nonempty (Over I ≌ Discrete PUnit.{1})] := by
  tfae_have 1 ↔ 2 := hasStrictInitialObjects_iff_forall_isInitial_isTerminal_over
  tfae_have 1 ↔ 3 := hasStrictInitialObjects_iff_forall_isInitial_isInitial_over
  tfae_have 1 ↔ 4 := hasStrictInitialObjects_iff_forall_isInitial_equiv_punit
  tfae_finish

section ChosenInitial

variable [HasInitial C]

/-- In a category `C` with an initial object `⊥_ C`, `C` has strict initial objects if and only if
every object of `Over (⊥_ C)` is terminal. -/
theorem hasStrictInitialObjects_iff_forall_isTerminal_over_initial :
    HasStrictInitialObjects C ↔ ∀ A : Over (⊥_ C), Nonempty (IsTerminal A) :=
  ⟨fun _ A ↦ ⟨_root_.CategoryTheory.Over.isTerminalOfIsInitial initialIsInitial A⟩,
    fun h ↦ hasStrictInitialObjects_of_initial_is_strict fun _ f ↦
      let ⟨hf⟩ := h (_root_.CategoryTheory.Over.mk f)
      isIso_of_isTerminal_over_mk f hf⟩

/-- In a category `C` with an initial object `⊥_ C`, `C` has strict initial objects if and only if
every object of `Over (⊥_ C)` is initial. -/
theorem hasStrictInitialObjects_iff_forall_isInitial_over_initial :
    HasStrictInitialObjects C ↔ ∀ A : Over (⊥_ C), Nonempty (IsInitial A) :=
  ⟨fun _ A ↦ ⟨Over.isInitialOfIsInitial initialIsInitial A⟩,
    fun h ↦ hasStrictInitialObjects_of_initial_is_strict fun _ f ↦
      let ⟨hf⟩ := h (_root_.CategoryTheory.Over.mk f)
      let ⟨hid⟩ := h (_root_.CategoryTheory.Over.mk (𝟙 (⊥_ C)))
      isIso_of_isInitial_over_mk f hf hid⟩

/-- In a category `C` with an initial object `⊥_ C`, `C` has strict initial objects if and only if
`Over (⊥_ C)` is equivalent to `Discrete PUnit.{1}`. -/
theorem hasStrictInitialObjects_iff_nonempty_over_initial_equiv_punit :
    HasStrictInitialObjects C ↔ Nonempty (Over (⊥_ C) ≌ Discrete PUnit.{1}) := by
  refine ⟨fun _ ↦ ⟨overEquivOfIsInitial.{0} (⊥_ C) initialIsInitial⟩, ?_⟩
  rintro ⟨e⟩
  exact hasStrictInitialObjects_iff_forall_isTerminal_over_initial.mpr
    fun A ↦ ⟨isTerminalOfEquivPUnit e A⟩

variable (C) in
/-- Chosen-initial slice characterizations of `HasStrictInitialObjects C` when `C` has an initial
object `⊥_ C`. -/
theorem hasStrictInitialObjects_over_initial_tfae :
    List.TFAE
      [HasStrictInitialObjects C,
        ∀ A : Over (⊥_ C), Nonempty (IsTerminal A),
        ∀ A : Over (⊥_ C), Nonempty (IsInitial A),
        Nonempty (Over (⊥_ C) ≌ Discrete PUnit.{1})] := by
  tfae_have 1 ↔ 2 := hasStrictInitialObjects_iff_forall_isTerminal_over_initial
  tfae_have 1 ↔ 3 := hasStrictInitialObjects_iff_forall_isInitial_over_initial
  tfae_have 1 ↔ 4 := hasStrictInitialObjects_iff_nonempty_over_initial_equiv_punit
  tfae_finish

end ChosenInitial

end HasStrictInitialObjectsIff

/-! ### Dual coslice characterizations of strict terminal objects -/

namespace Under

section StrictTerminalCoslice

variable {C : Type u} [Category.{v} C] [HasStrictTerminalObjects C] {T : C}

/-- If `C` has strict terminal objects and `T` is terminal, every object of `Under T` is initial:
its structure morphism is an isomorphism, identifying it with `Under.mk (𝟙 T)`. -/
noncomputable def isInitialOfIsTerminal (hT : IsTerminal T) (A : Under T) : IsInitial A :=
  _root_.CategoryTheory.Under.mkIdInitial.ofIso
    ((underEquivOfIsTerminal.{0} T hT).unitIso.app A).symm

/-- If `C` has strict terminal objects and `T` is terminal, every object of `Under T` is
terminal. -/
noncomputable def isTerminalOfIsTerminal (hT : IsTerminal T) (A : Under T) : IsTerminal A :=
  IsTerminal.ofUniqueHom (fun B ↦ (isInitialOfIsTerminal hT B).to A)
    (fun B f ↦ (isInitialOfIsTerminal hT B).hom_ext f _)

/-- The unique morphism from `B` into `Under.isTerminalOfIsTerminal hT A` agrees with
`(Under.isInitialOfIsTerminal hT B).to A`. -/
@[simp, grind =]
theorem isTerminalOfIsTerminal_from (hT : IsTerminal T) (A B : Under T) :
    (isTerminalOfIsTerminal hT A).from B = (isInitialOfIsTerminal hT B).to A :=
  (isInitialOfIsTerminal hT B).hom_ext _ _

/-- If `C` has strict terminal objects and `T` is terminal, every hom-type in `Under T` has a
unique inhabitant. -/
@[expose, instance_reducible]
noncomputable def uniqueHomOfIsTerminal (hT : IsTerminal T) (A B : Under T) : Unique (A ⟶ B) where
  default := (isInitialOfIsTerminal hT A).to B
  uniq f := (isInitialOfIsTerminal hT A).hom_ext f _

/-- The unique inhabitant of `Under.uniqueHomOfIsTerminal hT A B` is
`(Under.isInitialOfIsTerminal hT A).to B`. -/
@[simp]
theorem uniqueHomOfIsTerminal_default (hT : IsTerminal T) (A B : Under T) :
    (uniqueHomOfIsTerminal hT A B).default = (isInitialOfIsTerminal hT A).to B :=
  rfl

/-- If `C` has strict terminal objects and `T` is terminal, every hom-type in `Under T` is a
subsingleton. -/
theorem subsingleton_hom_of_isTerminal (hT : IsTerminal T) (A B : Under T) :
    Subsingleton (A ⟶ B) :=
  (uniqueHomOfIsTerminal hT A B).instSubsingleton

/-- If `C` has strict terminal objects and `T` is terminal, any two objects of `Under T` are
canonically isomorphic. -/
@[expose]
noncomputable def isoOfIsTerminal (hT : IsTerminal T) (A B : Under T) : A ≅ B :=
  (isInitialOfIsTerminal hT A).uniqueUpToIso (isInitialOfIsTerminal hT B)

/-- Definitional unfolding of `Under.isoOfIsTerminal hT A B` via `IsInitial.uniqueUpToIso`. -/
theorem isoOfIsTerminal_def (hT : IsTerminal T) (A B : Under T) :
    isoOfIsTerminal hT A B =
      (isInitialOfIsTerminal hT A).uniqueUpToIso (isInitialOfIsTerminal hT B) :=
  rfl

/-- The canonical isomorphism `Under.isoOfIsTerminal hT A A` is `Iso.refl A`. -/
@[simp, grind =]
theorem isoOfIsTerminal_refl (hT : IsTerminal T) (A : Under T) :
    isoOfIsTerminal hT A A = Iso.refl A := by
  have := subsingleton_hom_of_isTerminal hT A A
  exact Iso.ext (Subsingleton.elim _ _)

/-- Inverting `Under.isoOfIsTerminal hT A B` yields `Under.isoOfIsTerminal hT B A`. -/
@[simp, grind =]
theorem isoOfIsTerminal_symm (hT : IsTerminal T) (A B : Under T) :
    (isoOfIsTerminal hT A B).symm = isoOfIsTerminal hT B A :=
  rfl

/-- Composing `Under.isoOfIsTerminal hT A B` with `Under.isoOfIsTerminal hT B D` yields
`Under.isoOfIsTerminal hT A D`. -/
@[simp, grind =]
theorem isoOfIsTerminal_trans (hT : IsTerminal T) (A B D : Under T) :
    isoOfIsTerminal hT A B ≪≫ isoOfIsTerminal hT B D = isoOfIsTerminal hT A D := by
  have := subsingleton_hom_of_isTerminal hT A D
  exact Iso.ext (Subsingleton.elim _ _)

end StrictTerminalCoslice

end Under

section HasStrictTerminalObjectsIff

variable {C : Type u} [Category.{v} C]

/-- A category `C` has strict terminal objects if and only if for every terminal object `T : C`,
every object of the coslice category `Under T` is initial. -/
theorem hasStrictTerminalObjects_iff_forall_isTerminal_isInitial_under :
    HasStrictTerminalObjects C ↔
      ∀ ⦃T : C⦄, IsTerminal T → ∀ A : Under T, Nonempty (IsInitial A) :=
  ⟨fun _ _ hT A ↦ ⟨Under.isInitialOfIsTerminal hT A⟩, fun h ↦
    ⟨fun f hT ↦
      let ⟨hf⟩ := h hT (_root_.CategoryTheory.Under.mk f)
      isIso_of_isInitial_under_mk f hf⟩⟩

/-- A category `C` has strict terminal objects if and only if for every terminal object `T : C`,
every object of the coslice category `Under T` is terminal. -/
theorem hasStrictTerminalObjects_iff_forall_isTerminal_isTerminal_under :
    HasStrictTerminalObjects C ↔
      ∀ ⦃T : C⦄, IsTerminal T → ∀ A : Under T, Nonempty (IsTerminal A) :=
  ⟨fun _ _ hT A ↦ ⟨Under.isTerminalOfIsTerminal hT A⟩, fun h ↦
    ⟨fun f hT ↦
      let ⟨hf⟩ := h hT (_root_.CategoryTheory.Under.mk f)
      let ⟨hid⟩ := h hT (_root_.CategoryTheory.Under.mk (𝟙 _))
      isIso_of_isTerminal_under_mk f hf hid⟩⟩

/-- A category `C` has strict terminal objects if and only if for every terminal object `T : C`,
the coslice category `Under T` is equivalent to `Discrete PUnit.{1}`. -/
theorem hasStrictTerminalObjects_iff_forall_isTerminal_equiv_punit :
    HasStrictTerminalObjects C ↔
      ∀ ⦃T : C⦄, IsTerminal T → Nonempty (Under T ≌ Discrete PUnit.{1}) := by
  refine ⟨fun _ T hT ↦ ⟨underEquivOfIsTerminal.{0} T hT⟩, fun h ↦ ?_⟩
  rw [hasStrictTerminalObjects_iff_forall_isTerminal_isTerminal_under]
  intro T hT A
  obtain ⟨e⟩ := h hT
  exact ⟨isTerminalOfEquivPUnit e A⟩

variable (C) in
/-- Unconditional coslice characterizations of `HasStrictTerminalObjects C` (without assuming
`HasTerminal C`): `HasStrictTerminalObjects C` is equivalent to initiality, terminality, and
`Under T ≌ Discrete PUnit.{1}` for every terminal `T : C`. -/
theorem hasStrictTerminalObjects_under_tfae :
    List.TFAE
      [HasStrictTerminalObjects C,
        ∀ ⦃T : C⦄, IsTerminal T → ∀ A : Under T, Nonempty (IsInitial A),
        ∀ ⦃T : C⦄, IsTerminal T → ∀ A : Under T, Nonempty (IsTerminal A),
        ∀ ⦃T : C⦄, IsTerminal T → Nonempty (Under T ≌ Discrete PUnit.{1})] := by
  tfae_have 1 ↔ 2 := hasStrictTerminalObjects_iff_forall_isTerminal_isInitial_under
  tfae_have 1 ↔ 3 := hasStrictTerminalObjects_iff_forall_isTerminal_isTerminal_under
  tfae_have 1 ↔ 4 := hasStrictTerminalObjects_iff_forall_isTerminal_equiv_punit
  tfae_finish

section ChosenTerminal

variable [HasTerminal C]

/-- In a category `C` with a terminal object `⊤_ C`, `C` has strict terminal objects if and only if
every object of `Under (⊤_ C)` is initial. -/
theorem hasStrictTerminalObjects_iff_forall_isInitial_under_terminal :
    HasStrictTerminalObjects C ↔ ∀ A : Under (⊤_ C), Nonempty (IsInitial A) :=
  ⟨fun _ A ↦ ⟨Under.isInitialOfIsTerminal terminalIsTerminal A⟩,
    fun h ↦ hasStrictTerminalObjects_of_isTerminal_is_strict terminalIsTerminal fun f ↦
      let ⟨hf⟩ := h (_root_.CategoryTheory.Under.mk f)
      isIso_of_isInitial_under_mk f hf⟩

/-- In a category `C` with a terminal object `⊤_ C`, `C` has strict terminal objects if and only if
every object of `Under (⊤_ C)` is terminal. -/
theorem hasStrictTerminalObjects_iff_forall_isTerminal_under_terminal :
    HasStrictTerminalObjects C ↔ ∀ A : Under (⊤_ C), Nonempty (IsTerminal A) :=
  ⟨fun _ A ↦ ⟨Under.isTerminalOfIsTerminal terminalIsTerminal A⟩,
    fun h ↦ hasStrictTerminalObjects_of_isTerminal_is_strict terminalIsTerminal fun f ↦
      let ⟨hf⟩ := h (_root_.CategoryTheory.Under.mk f)
      let ⟨hid⟩ := h (_root_.CategoryTheory.Under.mk (𝟙 (⊤_ C)))
      isIso_of_isTerminal_under_mk f hf hid⟩

/-- In a category `C` with a terminal object `⊤_ C`, `C` has strict terminal objects if and only if
`Under (⊤_ C)` is equivalent to `Discrete PUnit.{1}`. -/
theorem hasStrictTerminalObjects_iff_nonempty_under_terminal_equiv_punit :
    HasStrictTerminalObjects C ↔ Nonempty (Under (⊤_ C) ≌ Discrete PUnit.{1}) := by
  refine ⟨fun _ ↦ ⟨underEquivOfIsTerminal.{0} (⊤_ C) terminalIsTerminal⟩, ?_⟩
  rintro ⟨e⟩
  exact hasStrictTerminalObjects_iff_forall_isTerminal_under_terminal.mpr
    fun A ↦ ⟨isTerminalOfEquivPUnit e A⟩

variable (C) in
/-- Chosen-terminal coslice characterizations of `HasStrictTerminalObjects C` when `C` has a
terminal object `⊤_ C`. -/
theorem hasStrictTerminalObjects_under_terminal_tfae :
    List.TFAE
      [HasStrictTerminalObjects C,
        ∀ A : Under (⊤_ C), Nonempty (IsInitial A),
        ∀ A : Under (⊤_ C), Nonempty (IsTerminal A),
        Nonempty (Under (⊤_ C) ≌ Discrete PUnit.{1})] := by
  tfae_have 1 ↔ 2 := hasStrictTerminalObjects_iff_forall_isInitial_under_terminal
  tfae_have 1 ↔ 3 := hasStrictTerminalObjects_iff_forall_isTerminal_under_terminal
  tfae_have 1 ↔ 4 := hasStrictTerminalObjects_iff_nonempty_under_terminal_equiv_punit
  tfae_finish

end ChosenTerminal

end HasStrictTerminalObjectsIff

/-! ### Inheritance across comma, costructured/structured arrow, slice, and coslice categories -/

namespace Comma

section GeneralComma

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {T : Type u₃} [Category.{v₃} T]

/-- Given `a₀ : A`, `b₀ : B`, and `hL : IsInitial (L.obj a₀)`, construct the comma object
`⟨a₀, b₀, hL.to (R.obj b₀)⟩` in `Comma L R`. -/
@[expose, simps]
noncomputable def initialMk {L : A ⥤ T} (R : B ⥤ T) (a₀ : A) (b₀ : B)
    (hL : IsInitial (L.obj a₀)) : Comma L R where
  left := a₀
  right := b₀
  hom := hL.to (R.obj b₀)

/-- Definitional unfolding of `Comma.initialMk R a₀ b₀ hL`. -/
theorem initialMk_def {L : A ⥤ T} (R : B ⥤ T) (a₀ : A) (b₀ : B) (hL : IsInitial (L.obj a₀)) :
    initialMk R a₀ b₀ hL = ⟨a₀, b₀, hL.to (R.obj b₀)⟩ :=
  rfl

/-- If `a₀` is initial in `A`, `b₀` is initial in `B`, and `L.obj a₀` is initial in `T`, then
`Comma.initialMk R a₀ b₀ hL` is initial in `Comma L R`. -/
noncomputable def isInitialInitialMk {L : A ⥤ T} (R : B ⥤ T) {a₀ : A} {b₀ : B}
    (ha : IsInitial a₀) (hb : IsInitial b₀) (hL : IsInitial (L.obj a₀)) :
    IsInitial (initialMk R a₀ b₀ hL) :=
  IsInitial.ofUniqueHom
    (fun Z ↦ { left := ha.to Z.left, right := hb.to Z.right, w := hL.hom_ext _ _ })
    (fun _ φ ↦ _root_.CategoryTheory.Comma.hom_ext φ _ (ha.hom_ext _ _) (hb.hom_ext _ _))

/-- The left component of `(Comma.isInitialInitialMk R ha hb hL).to Z` is `ha.to Z.left`. -/
@[simp, grind =]
theorem isInitialInitialMk_to_left {L : A ⥤ T} (R : B ⥤ T) {a₀ : A} {b₀ : B}
    (ha : IsInitial a₀) (hb : IsInitial b₀) (hL : IsInitial (L.obj a₀)) (Z : Comma L R) :
    ((isInitialInitialMk R ha hb hL).to Z).left = ha.to Z.left :=
  ha.hom_ext _ _

/-- The right component of `(Comma.isInitialInitialMk R ha hb hL).to Z` is `hb.to Z.right`. -/
@[simp, grind =]
theorem isInitialInitialMk_to_right {L : A ⥤ T} (R : B ⥤ T) {a₀ : A} {b₀ : B}
    (ha : IsInitial a₀) (hb : IsInitial b₀) (hL : IsInitial (L.obj a₀)) (Z : Comma L R) :
    ((isInitialInitialMk R ha hb hL).to Z).right = hb.to Z.right :=
  hb.hom_ext _ _

/-- If `A` and `B` have strict initial objects, `a₀` is initial in `A`, `b₀` is initial in `B`,
and `L.obj a₀` is initial in `T`, then `Comma L R` has strict initial objects. -/
theorem hasStrictInitialObjects_of_isInitial [HasStrictInitialObjects A]
    [HasStrictInitialObjects B] {L : A ⥤ T} (R : B ⥤ T) {a₀ : A} {b₀ : B}
    (ha : IsInitial a₀) (hb : IsInitial b₀) (hL : IsInitial (L.obj a₀)) :
    HasStrictInitialObjects (Comma L R) := by
  refine hasStrictInitialObjects_of_isInitial_is_strict
    (isInitialInitialMk R ha hb hL) fun φ ↦ ?_
  have : IsIso φ.left := ha.isIso_to φ.left
  have : IsIso φ.right := hb.isIso_to φ.right
  exact (_root_.CategoryTheory.Comma.isoMk (asIso φ.left) (asIso φ.right) φ.w).isIso_hom

/-- Given `a₀ : A`, `b₀ : B`, and `hR : IsTerminal (R.obj b₀)`, construct the comma object
`⟨a₀, b₀, hR.from (L.obj a₀)⟩` in `Comma L R`. -/
@[expose, simps]
noncomputable def terminalMk (L : A ⥤ T) {R : B ⥤ T} (a₀ : A) (b₀ : B)
    (hR : IsTerminal (R.obj b₀)) : Comma L R where
  left := a₀
  right := b₀
  hom := hR.from (L.obj a₀)

/-- Definitional unfolding of `Comma.terminalMk L a₀ b₀ hR`. -/
theorem terminalMk_def (L : A ⥤ T) {R : B ⥤ T} (a₀ : A) (b₀ : B) (hR : IsTerminal (R.obj b₀)) :
    terminalMk L a₀ b₀ hR = ⟨a₀, b₀, hR.from (L.obj a₀)⟩ :=
  rfl

/-- If `a₀` is terminal in `A`, `b₀` is terminal in `B`, and `R.obj b₀` is terminal in `T`, then
`Comma.terminalMk L a₀ b₀ hR` is terminal in `Comma L R`. -/
noncomputable def isTerminalTerminalMk (L : A ⥤ T) {R : B ⥤ T} {a₀ : A} {b₀ : B}
    (ha : IsTerminal a₀) (hb : IsTerminal b₀) (hR : IsTerminal (R.obj b₀)) :
    IsTerminal (terminalMk L a₀ b₀ hR) :=
  IsTerminal.ofUniqueHom
    (fun Z ↦ { left := ha.from Z.left, right := hb.from Z.right, w := hR.hom_ext _ _ })
    (fun _ φ ↦ _root_.CategoryTheory.Comma.hom_ext φ _ (ha.hom_ext _ _) (hb.hom_ext _ _))

/-- The left component of `(Comma.isTerminalTerminalMk L ha hb hR).from Z` is `ha.from Z.left`. -/
@[simp, grind =]
theorem isTerminalTerminalMk_from_left (L : A ⥤ T) {R : B ⥤ T} {a₀ : A} {b₀ : B}
    (ha : IsTerminal a₀) (hb : IsTerminal b₀) (hR : IsTerminal (R.obj b₀)) (Z : Comma L R) :
    ((isTerminalTerminalMk L ha hb hR).from Z).left = ha.from Z.left :=
  ha.hom_ext _ _

/-- The right component of `(Comma.isTerminalTerminalMk L ha hb hR).from Z` is `hb.from Z.right`.
-/
@[simp, grind =]
theorem isTerminalTerminalMk_from_right (L : A ⥤ T) {R : B ⥤ T} {a₀ : A} {b₀ : B}
    (ha : IsTerminal a₀) (hb : IsTerminal b₀) (hR : IsTerminal (R.obj b₀)) (Z : Comma L R) :
    ((isTerminalTerminalMk L ha hb hR).from Z).right = hb.from Z.right :=
  hb.hom_ext _ _

/-- If `A` and `B` have strict terminal objects, `a₀` is terminal in `A`, `b₀` is terminal in `B`,
and `R.obj b₀` is terminal in `T`, then `Comma L R` has strict terminal objects. -/
theorem hasStrictTerminalObjects_of_isTerminal [HasStrictTerminalObjects A]
    [HasStrictTerminalObjects B] (L : A ⥤ T) {R : B ⥤ T} {a₀ : A} {b₀ : B}
    (ha : IsTerminal a₀) (hb : IsTerminal b₀) (hR : IsTerminal (R.obj b₀)) :
    HasStrictTerminalObjects (Comma L R) := by
  refine hasStrictTerminalObjects_of_isTerminal_is_strict
    (isTerminalTerminalMk L ha hb hR) fun φ ↦ ?_
  have : IsIso φ.left := ha.isIso_from φ.left
  have : IsIso φ.right := hb.isIso_from φ.right
  exact (_root_.CategoryTheory.Comma.isoMk (asIso φ.left) (asIso φ.right) φ.w).isIso_hom

end GeneralComma

end Comma

namespace CostructuredArrow

variable {A : Type u₁} [Category.{v₁} A] {T : Type u₃} [Category.{v₃} T]

/-- If `a₀` is initial in `A` and `L.obj a₀` is initial in `T`, then
`CostructuredArrow.mk (hL.to X)` is initial in `CostructuredArrow L X`. -/
noncomputable def isInitialMk {L : A ⥤ T} (X : T) {a₀ : A} (ha : IsInitial a₀)
    (hL : IsInitial (L.obj a₀)) :
    IsInitial (_root_.CategoryTheory.CostructuredArrow.mk (hL.to X)) :=
  IsInitial.ofUniqueHom
    (fun Z ↦ _root_.CategoryTheory.CostructuredArrow.homMk (ha.to Z.left) (hL.hom_ext _ _))
    (fun _ φ ↦ _root_.CategoryTheory.CostructuredArrow.hom_ext φ _ (ha.hom_ext _ _))

/-- The underlying morphism of `(CostructuredArrow.isInitialMk X ha hL).to Z` is `ha.to Z.left`.
-/
@[simp, grind =]
theorem isInitialMk_to_left {L : A ⥤ T} (X : T) {a₀ : A} (ha : IsInitial a₀)
    (hL : IsInitial (L.obj a₀)) (Z : CostructuredArrow L X) :
    ((isInitialMk X ha hL).to Z).left = ha.to Z.left :=
  ha.hom_ext _ _

/-- If `A` has an initial object preserved by `L : A ⥤ T`, then `CostructuredArrow L X` has an
initial object. -/
scoped instance hasInitial [HasInitial A] (L : A ⥤ T) [PreservesColimit (Functor.empty.{0} A) L]
    (X : T) : HasInitial (CostructuredArrow L X) :=
  (isInitialMk X initialIsInitial (isColimitOfHasInitialOfPreservesColimit L)).hasInitial

/-- If `A` has strict initial objects, `a₀` is initial in `A`, and `L.obj a₀` is initial in `T`,
then `CostructuredArrow L X` has strict initial objects. -/
theorem hasStrictInitialObjects_of_isInitial [HasStrictInitialObjects A] {L : A ⥤ T} (X : T)
    {a₀ : A} (ha : IsInitial a₀) (hL : IsInitial (L.obj a₀)) :
    HasStrictInitialObjects (CostructuredArrow L X) := by
  refine hasStrictInitialObjects_of_isInitial_is_strict (isInitialMk X ha hL) fun φ ↦ ?_
  have : IsIso φ.left := ha.isIso_to φ.left
  exact (_root_.CategoryTheory.CostructuredArrow.isoMk (asIso φ.left)
    (_root_.CategoryTheory.CostructuredArrow.w φ)).isIso_hom

/-- If `A` has an initial object preserved by `L : A ⥤ T` and `A` has strict initial objects, then
`CostructuredArrow L X` has strict initial objects. -/
scoped instance hasStrictInitialObjects [HasInitial A] [HasStrictInitialObjects A] (L : A ⥤ T)
    [PreservesColimit (Functor.empty.{0} A) L] (X : T) :
    HasStrictInitialObjects (CostructuredArrow L X) :=
  hasStrictInitialObjects_of_isInitial X initialIsInitial
    (isColimitOfHasInitialOfPreservesColimit L)

end CostructuredArrow

namespace StructuredArrow

variable {B : Type u₂} [Category.{v₂} B] {T : Type u₃} [Category.{v₃} T]

/-- If `b₀` is terminal in `B` and `R.obj b₀` is terminal in `T`, then
`StructuredArrow.mk (hR.from X)` is terminal in `StructuredArrow X R`. -/
noncomputable def isTerminalMk (X : T) {R : B ⥤ T} {b₀ : B} (hb : IsTerminal b₀)
    (hR : IsTerminal (R.obj b₀)) :
    IsTerminal (_root_.CategoryTheory.StructuredArrow.mk (hR.from X)) :=
  IsTerminal.ofUniqueHom
    (fun Z ↦ _root_.CategoryTheory.StructuredArrow.homMk (hb.from Z.right) (hR.hom_ext _ _))
    (fun _ φ ↦ _root_.CategoryTheory.StructuredArrow.hom_ext φ _ (hb.hom_ext _ _))

/-- The underlying morphism of `(StructuredArrow.isTerminalMk X hb hR).from Z` is `hb.from Z.right`.
-/
@[simp, grind =]
theorem isTerminalMk_from_right (X : T) {R : B ⥤ T} {b₀ : B} (hb : IsTerminal b₀)
    (hR : IsTerminal (R.obj b₀)) (Z : StructuredArrow X R) :
    ((isTerminalMk X hb hR).from Z).right = hb.from Z.right :=
  hb.hom_ext _ _

/-- If `B` has a terminal object preserved by `R : B ⥤ T`, then `StructuredArrow X R` has a
terminal object. -/
scoped instance hasTerminal [HasTerminal B] (X : T) (R : B ⥤ T)
    [PreservesLimit (Functor.empty.{0} B) R] : HasTerminal (StructuredArrow X R) :=
  (isTerminalMk X terminalIsTerminal (isLimitOfHasTerminalOfPreservesLimit R)).hasTerminal

/-- If `B` has strict terminal objects, `b₀` is terminal in `B`, and `R.obj b₀` is terminal in `T`,
then `StructuredArrow X R` has strict terminal objects. -/
theorem hasStrictTerminalObjects_of_isTerminal [HasStrictTerminalObjects B] (X : T) {R : B ⥤ T}
    {b₀ : B} (hb : IsTerminal b₀) (hR : IsTerminal (R.obj b₀)) :
    HasStrictTerminalObjects (StructuredArrow X R) := by
  refine hasStrictTerminalObjects_of_isTerminal_is_strict (isTerminalMk X hb hR) fun φ ↦ ?_
  have : IsIso φ.right := hb.isIso_from φ.right
  exact (_root_.CategoryTheory.StructuredArrow.isoMk (asIso φ.right)
    (_root_.CategoryTheory.StructuredArrow.w φ)).isIso_hom

/-- If `B` has a terminal object preserved by `R : B ⥤ T` and `B` has strict terminal objects,
then `StructuredArrow X R` has strict terminal objects. -/
scoped instance hasStrictTerminalObjects [HasTerminal B] [HasStrictTerminalObjects B] (X : T)
    (R : B ⥤ T) [PreservesLimit (Functor.empty.{0} B) R] :
    HasStrictTerminalObjects (StructuredArrow X R) :=
  hasStrictTerminalObjects_of_isTerminal X terminalIsTerminal
    (isLimitOfHasTerminalOfPreservesLimit R)

end StructuredArrow

namespace Over

variable {C : Type u} [Category.{v} C]

/-- Any object `Z : Over X` whose underlying object `Z.left` is initial in `C` is initial in
`Over X`. -/
noncomputable def isInitialOfIsInitialLeft {X : C} {Z : Over X} (hZ : IsInitial Z.left) :
    IsInitial Z :=
  IsInitial.ofUniqueHom
    (fun B ↦ _root_.CategoryTheory.Over.homMk (hZ.to B.left) (hZ.hom_ext _ _))
    (fun _ φ ↦ _root_.CategoryTheory.Over.OverMorphism.ext (hZ.hom_ext φ.left _))

/-- The underlying morphism of `(Over.isInitialOfIsInitialLeft hZ).to B` is `hZ.to B.left`. -/
@[simp, grind =]
theorem isInitialOfIsInitialLeft_to_left {X : C} {Z : Over X} (hZ : IsInitial Z.left)
    (B : Over X) : ((isInitialOfIsInitialLeft hZ).to B).left = hZ.to B.left :=
  hZ.hom_ext _ _

/-- For an initial object `I : C` and any `X : C`, `Over.mk (hI.to X)` is initial in `Over X`. -/
noncomputable def isInitialMkOfIsInitial {I : C} (hI : IsInitial I) (X : C) :
    IsInitial (_root_.CategoryTheory.Over.mk (hI.to X)) :=
  isInitialOfIsInitialLeft hI

/-- The underlying morphism of `(Over.isInitialMkOfIsInitial hI X).to B` is `hI.to B.left`. -/
@[simp, grind =]
theorem isInitialMkOfIsInitial_to_left {I : C} (hI : IsInitial I) (X : C) (B : Over X) :
    ((isInitialMkOfIsInitial hI X).to B).left = hI.to B.left :=
  hI.hom_ext _ _

/-- If `C` has an initial object, then every slice category `Over X` has an initial object. -/
scoped instance hasInitial [HasInitial C] (X : C) : HasInitial (Over X) :=
  (isInitialMkOfIsInitial initialIsInitial X).hasInitial

/-- When `C` has an initial object, any initial object `Z : Over X` has initial underlying object
`Z.left` in `C`. -/
noncomputable def isInitialLeftOfIsInitial [HasInitial C] {X : C} {Z : Over X}
    (hZ : IsInitial Z) : IsInitial Z.left :=
  initialIsInitial.ofIso
    ((_root_.CategoryTheory.Over.forget X).mapIso
      (hZ.uniqueUpToIso (isInitialMkOfIsInitial initialIsInitial X))).symm

/-- When `C` has an initial object, an object `Z : Over X` is initial in `Over X` if and only if
its underlying object `Z.left` is initial in `C`. -/
@[expose, simps]
noncomputable def isInitialEquivIsInitialLeft [HasInitial C] {X : C} (Z : Over X) :
    IsInitial Z ≃ IsInitial Z.left where
  toFun := isInitialLeftOfIsInitial
  invFun := isInitialOfIsInitialLeft
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- If `C` has strict initial objects and `hI : IsInitial I`, then `Over X` has strict initial
objects for every `X : C`. -/
theorem hasStrictInitialObjects_of_isInitial [HasStrictInitialObjects C] {I : C}
    (hI : IsInitial I) (X : C) : HasStrictInitialObjects (Over X) := by
  refine hasStrictInitialObjects_of_isInitial_is_strict (isInitialMkOfIsInitial hI X) fun φ ↦ ?_
  have : IsIso φ.left := hI.isIso_to φ.left
  exact (_root_.CategoryTheory.Over.isoMk (asIso φ.left)
    (_root_.CategoryTheory.Over.w φ)).isIso_hom

/-- If `C` has an initial object and strict initial objects, then every slice category `Over X`
has strict initial objects. -/
scoped instance hasStrictInitialObjects [HasInitial C] [HasStrictInitialObjects C] (X : C) :
    HasStrictInitialObjects (Over X) :=
  hasStrictInitialObjects_of_isInitial initialIsInitial X

/-- Base change `Over.pullback f` along `f : X ⟶ Y` sends any initial object `I : Over Y` to an
initial object of `Over X` when `C` has an initial object and strict initial objects. -/
noncomputable def isInitialPullbackObj [HasInitial C] [HasStrictInitialObjects C] {X Y : C}
    (f : X ⟶ Y) [HasPullbacksAlong f] {I : Over Y} (hI : IsInitial I) :
    IsInitial ((_root_.CategoryTheory.Over.pullback f).obj I) :=
  isInitialOfIsInitialLeft ((isInitialLeftOfIsInitial hI).ofStrict (pullback.fst I.hom f))

/-- In a category with an initial object and strict initial objects, base change `Over.pullback f`
preserves initial objects (colimits of the empty diagram). -/
scoped instance preservesColimitEmptyPullback [HasInitial C] [HasStrictInitialObjects C] {X Y : C}
    (f : X ⟶ Y) [HasPullbacksAlong f] :
    PreservesColimit (Functor.empty.{0} (Over Y)) (_root_.CategoryTheory.Over.pullback f) :=
  preservesInitial_of_iso (_root_.CategoryTheory.Over.pullback f)
    (initialIsInitial.uniqueUpToIso (isInitialPullbackObj f initialIsInitial))

end Over

namespace Under

variable {C : Type u} [Category.{v} C]

/-- Any object `Z : Under X` whose underlying object `Z.right` is terminal in `C` is terminal in
`Under X`. -/
noncomputable def isTerminalOfIsTerminalRight {X : C} {Z : Under X} (hZ : IsTerminal Z.right) :
    IsTerminal Z :=
  IsTerminal.ofUniqueHom
    (fun B ↦ _root_.CategoryTheory.Under.homMk (hZ.from B.right) (hZ.hom_ext _ _))
    (fun _ φ ↦ _root_.CategoryTheory.Under.UnderMorphism.ext (hZ.hom_ext φ.right _))

/-- The underlying morphism of `(Under.isTerminalOfIsTerminalRight hZ).from B` is `hZ.from B.right`.
-/
@[simp, grind =]
theorem isTerminalOfIsTerminalRight_from_right {X : C} {Z : Under X} (hZ : IsTerminal Z.right)
    (B : Under X) : ((isTerminalOfIsTerminalRight hZ).from B).right = hZ.from B.right :=
  hZ.hom_ext _ _

/-- For a terminal object `T : C` and any `X : C`, `Under.mk (hT.from X)` is terminal in
`Under X`. -/
noncomputable def isTerminalMkOfIsTerminal {T : C} (hT : IsTerminal T) (X : C) :
    IsTerminal (_root_.CategoryTheory.Under.mk (hT.from X)) :=
  isTerminalOfIsTerminalRight hT

/-- The underlying morphism of `(Under.isTerminalMkOfIsTerminal hT X).from B` is `hT.from B.right`.
-/
@[simp, grind =]
theorem isTerminalMkOfIsTerminal_from_right {T : C} (hT : IsTerminal T) (X : C) (B : Under X) :
    ((isTerminalMkOfIsTerminal hT X).from B).right = hT.from B.right :=
  hT.hom_ext _ _

/-- If `C` has a terminal object, then every coslice category `Under X` has a terminal object. -/
scoped instance hasTerminal [HasTerminal C] (X : C) : HasTerminal (Under X) :=
  (isTerminalMkOfIsTerminal terminalIsTerminal X).hasTerminal

/-- When `C` has a terminal object, any terminal object `Z : Under X` has terminal underlying
object `Z.right` in `C`. -/
noncomputable def isTerminalRightOfIsTerminal [HasTerminal C] {X : C} {Z : Under X}
    (hZ : IsTerminal Z) : IsTerminal Z.right :=
  terminalIsTerminal.ofIso
    ((_root_.CategoryTheory.Under.forget X).mapIso
      ((isTerminalMkOfIsTerminal terminalIsTerminal X).uniqueUpToIso hZ))

/-- When `C` has a terminal object, an object `Z : Under X` is terminal in `Under X` if and only if
its underlying object `Z.right` is terminal in `C`. -/
@[expose, simps]
noncomputable def isTerminalEquivIsTerminalRight [HasTerminal C] {X : C} (Z : Under X) :
    IsTerminal Z ≃ IsTerminal Z.right where
  toFun := isTerminalRightOfIsTerminal
  invFun := isTerminalOfIsTerminalRight
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- If `C` has strict terminal objects and `hT : IsTerminal T`, then `Under X` has strict terminal
objects for every `X : C`. -/
theorem hasStrictTerminalObjects_of_isTerminal [HasStrictTerminalObjects C] {T : C}
    (hT : IsTerminal T) (X : C) : HasStrictTerminalObjects (Under X) := by
  refine hasStrictTerminalObjects_of_isTerminal_is_strict (isTerminalMkOfIsTerminal hT X) fun φ ↦ ?_
  have : IsIso φ.right := hT.isIso_from φ.right
  exact (_root_.CategoryTheory.Under.isoMk (asIso φ.right)
    (_root_.CategoryTheory.Under.w φ)).isIso_hom

/-- If `C` has a terminal object and strict terminal objects, then every coslice category `Under X`
has strict terminal objects. -/
scoped instance hasStrictTerminalObjects [HasTerminal C] [HasStrictTerminalObjects C] (X : C) :
    HasStrictTerminalObjects (Under X) :=
  hasStrictTerminalObjects_of_isTerminal terminalIsTerminal X

/-- Cobase change `Under.pushout f` along `f : X ⟶ Y` sends any terminal object `T : Under X` to a
terminal object of `Under Y` when `C` has a terminal object and strict terminal objects. -/
noncomputable def isTerminalPushoutObj [HasTerminal C] [HasStrictTerminalObjects C] {X Y : C}
    (f : X ⟶ Y) [HasPushoutsAlong f] {T : Under X} (hT : IsTerminal T) :
    IsTerminal ((_root_.CategoryTheory.Under.pushout f).obj T) :=
  isTerminalOfIsTerminalRight ((isTerminalRightOfIsTerminal hT).ofStrict (pushout.inl T.hom f))

/-- In a category with a terminal object and strict terminal objects, cobase change
`Under.pushout f` preserves terminal objects (limits of the empty diagram). -/
scoped instance preservesLimitEmptyPushout [HasTerminal C] [HasStrictTerminalObjects C] {X Y : C}
    (f : X ⟶ Y) [HasPushoutsAlong f] :
    PreservesLimit (Functor.empty.{0} (Under X)) (_root_.CategoryTheory.Under.pushout f) :=
  preservesTerminal_of_iso (_root_.CategoryTheory.Under.pushout f)
    ((isTerminalPushoutObj f terminalIsTerminal).uniqueUpToIso terminalIsTerminal)

end Under

/-! ### Positive, negative, and boundary witnesses -/

section Witnesses

open scoped Over Under

/-- Positive witness on `ℤ : Type 0`: the slice category `Over (ℤ : Type 0)` has strict initial
objects. -/
theorem hasStrictInitialObjects_over_int : HasStrictInitialObjects (Over (ℤ : Type 0)) :=
  inferInstance

/-- Positive base-change witness on `ℤ : Type 0`: for every morphism `f : ℤ ⟶ ℤ` in `Type 0`,
`Over.pullback f` preserves initial objects. -/
theorem preservesColimit_empty_over_pullback_int (f : (ℤ : Type 0) ⟶ (ℤ : Type 0)) :
    PreservesColimit (Functor.empty.{0} (Over (ℤ : Type 0)))
      (_root_.CategoryTheory.Over.pullback f) :=
  inferInstance

/-- Combined positive witness on `Over (ℤ : Type 0)`: `Over (ℤ : Type 0)` is simultaneously replete
(`TauCeti.isReplete_over`), admits an initial object, and has strict initial objects. -/
theorem isReplete_and_hasStrictInitialObjects_over_int :
    TauCeti.IsReplete (Over (ℤ : Type 0)) ∧ HasInitial (Over (ℤ : Type 0)) ∧
      HasStrictInitialObjects (Over (ℤ : Type 0)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The coslice category `Under (ℤ : Type 0)` has an initial object (`Under.mk (𝟙 ℤ)`). -/
theorem hasInitial_under_int : HasInitial (Under (ℤ : Type 0)) :=
  inferInstance

/-- Negative witness on `ℤ : Type 0`: the coslice category `Under (ℤ : Type 0)` does not have
strict initial objects, witnessed by `Sum.inl : ℤ → ℤ ⊕ Unit` and its non-bijective retraction
`Sum.elim id (fun _ ↦ 0)`. -/
theorem not_hasStrictInitialObjects_under_int :
    ¬ HasStrictInitialObjects (Under (ℤ : Type 0)) := by
  intro h
  let I₀ : Under (ℤ : Type 0) := _root_.CategoryTheory.Under.mk (𝟙 (ℤ : Type 0))
  let hI₀ : IsInitial I₀ := _root_.CategoryTheory.Under.mkIdInitial
  let A : Under (ℤ : Type 0) :=
    _root_.CategoryTheory.Under.mk (TypeCat.ofHom (Sum.inl : ℤ → ℤ ⊕ Unit))
  let φ : A ⟶ I₀ :=
    _root_.CategoryTheory.Under.homMk (TypeCat.ofHom (Sum.elim id (fun _ : Unit ↦ (0 : ℤ)))) rfl
  have : IsIso φ := hI₀.isIso_to φ
  have : IsIso φ.right := (_root_.CategoryTheory.Under.forget (ℤ : Type 0)).map_isIso φ
  have hid := IsIso.hom_inv_id (f := φ.right)
  have h1 : (inv φ.right) (φ.right (Sum.inl (0 : ℤ))) = Sum.inl (0 : ℤ) :=
    congrArg (fun g : A.right ⟶ A.right ↦ g (Sum.inl (0 : ℤ))) hid
  have h2 : (inv φ.right) (φ.right (Sum.inr ())) = Sum.inr () :=
    congrArg (fun g : A.right ⟶ A.right ↦ g (Sum.inr ())) hid
  have heval : φ.right (Sum.inl (0 : ℤ)) = φ.right (Sum.inr ()) := rfl
  rw [heval] at h1
  exact nomatch h1.symm.trans h2

/-- Combined negative witness on `Under (ℤ : Type 0)`: `Under (ℤ : Type 0)` admits an initial
object yet fails to have strict initial objects. -/
theorem hasInitial_and_not_hasStrictInitialObjects_under_int :
    HasInitial (Under (ℤ : Type 0)) ∧ ¬ HasStrictInitialObjects (Under (ℤ : Type 0)) :=
  ⟨hasInitial_under_int, not_hasStrictInitialObjects_under_int⟩

private inductive BoundaryObj : Type | a | b | c

private inductive BoundaryHom : BoundaryObj → BoundaryObj → Type
  | idA : BoundaryHom .a .a
  | idemA : BoundaryHom .a .a
  | toA : BoundaryHom .b .a
  | toB : BoundaryHom .a .b
  | idB : BoundaryHom .b .b
  | idC : BoundaryHom .c .c

private def BoundaryHom.id : (x : BoundaryObj) → BoundaryHom x x
  | .a => .idA | .b => .idB | .c => .idC

private def BoundaryHom.comp : {x y z : BoundaryObj} →
    BoundaryHom x y → BoundaryHom y z → BoundaryHom x z
  | _, _, _, .idA, g => g
  | _, _, _, .idB, g => g
  | _, _, _, .idC, g => g
  | _, _, _, f, .idA => f
  | _, _, _, f, .idB => f
  | _, _, _, .idemA, .idemA => .idemA
  | _, _, _, .idemA, .toB => .toB
  | _, _, _, .toA, .idemA => .toA
  | _, _, _, .toA, .toB => .idB
  | _, _, _, .toB, .toA => .idemA

private local instance instSmallCategoryBoundaryObj : SmallCategory BoundaryObj where
  Hom := BoundaryHom
  id := BoundaryHom.id
  comp := BoundaryHom.comp
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

private lemma boundaryObj_not_isInitial : (X : BoundaryObj) → IsInitial X → False
  | .a, hX => nomatch (hX.to .c : BoundaryObj.a ⟶ .c)
  | .b, hX => nomatch (hX.to .c : BoundaryObj.b ⟶ .c)
  | .c, hX => nomatch (hX.to .a : BoundaryObj.c ⟶ .a)

private lemma boundaryObj_not_hasInitial : ¬ HasInitial BoundaryObj := fun _ ↦
  boundaryObj_not_isInitial (⊥_ BoundaryObj) initialIsInitial

private lemma boundaryObj_hasStrictInitialObjects : HasStrictInitialObjects BoundaryObj where
  out _ hI := (boundaryObj_not_isInitial _ hI).elim

private def boundaryObjEquivFinThree : BoundaryObj ≃ Fin 3 where
  toFun | .a => 0 | .b => 1 | .c => 2
  invFun | ⟨0, _⟩ => .a | ⟨1, _⟩ => .b | ⟨_ + 2, _⟩ => .c
  left_inv x := by cases x <;> rfl
  right_inv | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

private noncomputable def boundaryOverIsInitial :
    IsInitial (_root_.CategoryTheory.Over.mk (𝟙 BoundaryObj.b)) :=
  IsInitial.ofUniqueHom
    (fun | ⟨.a, _, .toB⟩ => _root_.CategoryTheory.Over.homMk BoundaryHom.toA rfl
         | ⟨.b, _, .idB⟩ => _root_.CategoryTheory.Over.homMk BoundaryHom.idB rfl)
    (fun ⟨_, _, wHom⟩ φ ↦
      _root_.CategoryTheory.Over.OverMorphism.ext (by cases wHom <;> cases φ.left <;> rfl))

private lemma boundaryOver_homMk_toB_not_isIso :
    ¬ IsIso (_root_.CategoryTheory.Over.homMk (BoundaryHom.toB : BoundaryObj.a ⟶ .b) rfl :
      _root_.CategoryTheory.Over.mk (BoundaryHom.toB : BoundaryObj.a ⟶ .b) ⟶
        _root_.CategoryTheory.Over.mk (𝟙 BoundaryObj.b)) := fun _ ↦ by
  let φ : _root_.CategoryTheory.Over.mk (BoundaryHom.toB : BoundaryObj.a ⟶ .b) ⟶
      _root_.CategoryTheory.Over.mk (𝟙 BoundaryObj.b) :=
    _root_.CategoryTheory.Over.homMk (BoundaryHom.toB : BoundaryObj.a ⟶ .b) rfl
  have : IsIso φ.left := _root_.CategoryTheory.Over.isIso_left φ
  have hid := IsIso.hom_inv_id φ.left
  rcases hinv : inv φ.left with _ | _ | _
  change BoundaryHom.toB ≫ inv φ.left = BoundaryHom.idA at hid
  rw [hinv] at hid
  exact nomatch hid

/-- Boundary witness showing `[HasInitial C]` cannot be omitted from `Over.hasStrictInitialObjects`:
there exists a three-object category `D` (`Nonempty (D ≃ Fin 3)`) and `a : D` with `¬ HasInitial D`,
`HasStrictInitialObjects D`, `IsInitial (Over.mk (𝟙 a))`, and a non-iso into `Over.mk (𝟙 a)`. -/
theorem exists_hasStrictInitialObjects_not_hasStrictInitialObjects_over :
    ∃ (D : Type) (a : D), ∃ inst : SmallCategory D,
      Nonempty (D ≃ Fin 3) ∧ ¬ @HasInitial D inst ∧ @HasStrictInitialObjects D inst ∧
        Nonempty (IsInitial (_root_.CategoryTheory.Over.mk (𝟙 a))) ∧ HasInitial (Over a) ∧
          (∃ (X : Over a) (φ : X ⟶ _root_.CategoryTheory.Over.mk (𝟙 a)), ¬ IsIso φ) ∧
            ¬ HasStrictInitialObjects (Over a) :=
  ⟨BoundaryObj, .b, inferInstance, ⟨boundaryObjEquivFinThree⟩, boundaryObj_not_hasInitial,
    boundaryObj_hasStrictInitialObjects, ⟨boundaryOverIsInitial⟩, boundaryOverIsInitial.hasInitial,
    ⟨_root_.CategoryTheory.Over.mk (BoundaryHom.toB : BoundaryObj.a ⟶ .b),
      _root_.CategoryTheory.Over.homMk (BoundaryHom.toB : BoundaryObj.a ⟶ .b) rfl,
      boundaryOver_homMk_toB_not_isIso⟩,
    fun _ ↦ boundaryOver_homMk_toB_not_isIso (boundaryOverIsInitial.isIso_to _)⟩

end Witnesses

end PaperLib.CategoryTheory
