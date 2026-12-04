module

public import PaperLib.CategoryTheory.Exact.HomotopyTorsion.HomotopyKernel

/-!
# Pre-Pointed Categories, Monads, Pre-Radical Reconstruction, and Characterization

This module characterizes pre-pointed categories (`C ⊣ U ⊣ D` with `U` fully faithful) among
categories equipped with a structure of nullhomotopies, studies trivial objects, closed ideals,
and orthogonality for pre-(co)radicals, monads, comonads, fully faithful adjunctions, and arrow
categories, and reconstructs pre-(co)radicals from identity homotopy (co)kernels, all proved
under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.NullhomotopyStructure.kernelObj`, `kernelMor`, `kernelHom`,
  `kernelEndofunctor`, `kernelPreradical`, `kernelEndofunctorIso`, `ofPreradicalKernelEquiv`,
  `ofPreradicalKernelIso`, `ofPreradicalKernelUliftIso`.
- `PaperLib.CategoryTheory.NullhomotopyStructure.cokernelObj`, `cokernelMor`, `cokernelHom`,
  `cokernelEndofunctor`, `cokernelPrecoradical`, `cokernelEndofunctorIso`,
  `ofPrecoradicalCokernelEquiv`, `ofPrecoradicalCokernelIso`, `ofPrecoradicalCokernelUliftIso`.
- `PaperLib.CategoryTheory.NullhomotopyStructure.cokernelAdjunction`, `reflectiveTrivialObj`,
  `kernelAdjunction`, `coreflectiveTrivialObj`, `trivialObjAdjunctionTriple`,
  `ofPreradicalTrivialObjIso`, `ofPrecoradicalTrivialObjIso`, `ofBipreradicalTrivialObjIso`,
  `ofPreradicalTrivialObjUliftIso`, `ofPrecoradicalTrivialObjUliftIso`,
  `ofBipreradicalTrivialObjUliftIso`.

## Main results

- `PaperLib.CategoryTheory.NullhomotopyStructure.trivialObj_ofPrecoradical_iff`,
  `trivialObj_ofPreradical_iff`, `associatedIdeal_ofPrecoradical_monad`,
  `associatedIdeal_ofPrecoradical_monad_eq_essImage`, `associatedIdeal_ofPreradical_comonad`,
  `associatedIdeal_ofPreradical_comonad_eq_essImage`, `associatedIdeal_ofPrecoradical_adj`,
  `trivialObj_ofPrecoradical_adj`, `isOrthogonal_of_trivialObj_ofPrecoradical_adj`,
  `associatedIdeal_ofPreradical_adj`, `trivialObj_ofPreradical_adj`,
  `isOrthogonal_of_trivialObj_ofPreradical_adj`.
- `PaperLib.CategoryTheory.Adjunction.Triple.trivialObj_ofPrecoradical`,
  `trivialObj_ofPreradical`, `trivialObj_ofBipreradical`, `associatedIdeal_ofPrecoradical`,
  `associatedIdeal_ofPreradical`, `associatedIdeal_ofBipreradical`,
  `isOrthogonal_of_trivialObj_ofPrecoradical`, `isOrthogonal_of_trivialObj_ofPreradical`,
  `isOrthogonal_of_trivialObj_ofBipreradical`.
- `PaperLib.CategoryTheory.Arrow.trivialObj_nullhomotopyStructure_iff`,
  `mem_essImage_idFunc_iff`, `trivialObj_associatedIdeal_iff`, `isOrthogonal_of_isIso`.
- `PaperLib.CategoryTheory.NullhomotopyStructure.isHomotopyKernel_kernelPreradical_app`,
  `isHomotopyCokernel_cokernelPrecoradical_app`, `trivialObj_cokernelObj`, `trivialObj_kernelObj`.
- `PaperLib.CategoryTheory.exists_prepointed_char_arrow_type`,
  `exists_precoradical_not_isClosedIdeal_fin_three`,
  `exists_faithful_adjunction_trivialObj_not_essImage_not_isOrthogonal`.


## References

- Francis Borceux, *Handbook of Categorical Algebra: Volume 1*, Cambridge Univ. Press, 1994.
- C. Cassidy, M. Hébert, and G. M. Kelly, J. Austral. Math. Soc. Ser. A **38** (1985), 287–329.
- Marco Grandis, Cah. Topol. Géom. Différ. Catég. **33** (1992), 135–175.
- Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Springer, 1998.

## Tags

category theory, pre-pointed category, nullhomotopy structure, pre-radical, monad, adjoint triple
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

/-! ## Trivial objects, closed ideals, and orthogonality for monads, comonads, and adjunctions -/

namespace NullhomotopyStructure
section MonadsAndAdjunctions
universe v₁ v₂ u₁ u₂
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- An object `X` is `(ofPrecoradical γ)`-trivial if and only if `γ.app X` is a split mono. -/
theorem trivialObj_ofPrecoradical_iff {S : B ⥤ B} (γ : 𝟭 B ⟶ S) (X : B) :
    (ofPrecoradical γ).trivialObj X ↔ IsSplitMono (γ.app X) := by
  rw [trivialObj_iff]
  exact ⟨fun ⟨φ⟩ ↦ ⟨⟨φ.1, φ.2⟩⟩, fun ⟨⟨s⟩⟩ ↦ ⟨⟨s.retraction, s.id⟩⟩⟩

/-- An object `X` is `(ofPreradical β)`-trivial if and only if `β.app X` is a split epi. -/
theorem trivialObj_ofPreradical_iff {R : B ⥤ B} (β : R ⟶ 𝟭 B) (X : B) :
    (ofPreradical β).trivialObj X ↔ IsSplitEpi (β.app X) := by
  rw [trivialObj_iff]
  exact ⟨fun ⟨ψ⟩ ↦ ⟨⟨ψ.1, ψ.2⟩⟩, fun ⟨⟨s⟩⟩ ↦ ⟨⟨s.section_, s.id⟩⟩⟩

/-- Every Eilenberg--Moore `S`-algebra has an `(ofPrecoradical S.η)`-trivial carrier. -/
theorem trivialObj_ofPrecoradical_of_algebra (S : Monad B) (X : Monad.Algebra S) :
    (ofPrecoradical S.η).trivialObj X.A :=
  (trivialObj_iff _ _).2 ⟨⟨X.a, X.unit⟩⟩

/-- Every free object `S.obj X` of a monad `S` is `(ofPrecoradical S.η)`-trivial. -/
theorem trivialObj_ofPrecoradical_monad_obj (S : Monad B) (X : B) :
    (ofPrecoradical S.η).trivialObj (S.obj X) :=
  trivialObj_ofPrecoradical_of_algebra S ((Monad.free S).obj X)

/-- For a monad `S`, the associated ideal of `ofPrecoradical S.η` consists of morphisms factoring
through objects of the form `S.obj Z`. -/
theorem associatedIdeal_ofPrecoradical_monad (S : Monad B) :
    (ofPrecoradical S.η).associatedIdeal =
      ObjectProperty.idealOf (CategoryTheory.ObjectProperty.ofObj S.obj) := by
  ext X Y g
  simp only [associatedIdeal_iff, ObjectProperty.idealOf_iff,
    CategoryTheory.ObjectProperty.factorsThrough_iff, CategoryTheory.ObjectProperty.ofObj_iff]
  refine ⟨fun ⟨φ⟩ ↦ ⟨S.obj X, ⟨X, rfl⟩, S.η.app X, φ.1, φ.2.symm⟩, ?_⟩
  rintro ⟨_, ⟨Z, rfl⟩, a, b, rfl⟩
  refine ⟨⟨S.map a ≫ S.μ.app Z ≫ b, ?_⟩⟩
  have hnat : S.η.app X ≫ S.map a = a ≫ S.η.app (S.obj Z) := (S.η.naturality a).symm
  rw [← Category.assoc, hnat]
  simp

/-- For a monad `S`, the associated ideal of `ofPrecoradical S.η` equals
`ObjectProperty.idealOf S.toFunctor.essImage`. -/
theorem associatedIdeal_ofPrecoradical_monad_eq_essImage (S : Monad B) :
    (ofPrecoradical S.η).associatedIdeal = ObjectProperty.idealOf S.toFunctor.essImage := by
  rw [associatedIdeal_ofPrecoradical_monad]
  ext X Y g
  simp only [ObjectProperty.idealOf_iff, CategoryTheory.ObjectProperty.factorsThrough_iff,
    CategoryTheory.ObjectProperty.ofObj_iff]
  refine ⟨fun ⟨_, ⟨Z, rfl⟩, a, b, h⟩ ↦ ⟨S.obj Z, S.toFunctor.obj_mem_essImage Z, a, b, h⟩, ?_⟩
  rintro ⟨_, ⟨Z, ⟨e⟩⟩, a, b, h⟩
  exact ⟨S.obj Z, ⟨Z, rfl⟩, a ≫ e.inv, e.hom ≫ b, by simp [h]⟩

instance isClosedIdeal_associatedIdeal_ofPrecoradical_monad (S : Monad B) :
    MorphismProperty.IsClosedIdeal (ofPrecoradical S.η).associatedIdeal := by
  rw [associatedIdeal_ofPrecoradical_monad]
  infer_instance

/-- Every Eilenberg--Moore `R`-coalgebra has an `(ofPreradical R.ε)`-trivial carrier. -/
theorem trivialObj_ofPreradical_of_coalgebra (R : Comonad B) (X : Comonad.Coalgebra R) :
    (ofPreradical R.ε).trivialObj X.A :=
  (trivialObj_iff _ _).2 ⟨⟨X.a, X.counit⟩⟩

/-- Every cofree object `R.obj X` of a comonad `R` is `(ofPreradical R.ε)`-trivial. -/
theorem trivialObj_ofPreradical_comonad_obj (R : Comonad B) (X : B) :
    (ofPreradical R.ε).trivialObj (R.obj X) :=
  trivialObj_ofPreradical_of_coalgebra R ((Comonad.cofree R).obj X)

/-- For a comonad `R`, the associated ideal of `ofPreradical R.ε` consists of morphisms factoring
through objects of the form `R.obj Z`. -/
theorem associatedIdeal_ofPreradical_comonad (R : Comonad B) :
    (ofPreradical R.ε).associatedIdeal =
      ObjectProperty.idealOf (CategoryTheory.ObjectProperty.ofObj R.obj) := by
  ext X Y g
  simp only [associatedIdeal_iff, ObjectProperty.idealOf_iff,
    CategoryTheory.ObjectProperty.factorsThrough_iff, CategoryTheory.ObjectProperty.ofObj_iff]
  refine ⟨fun ⟨ψ⟩ ↦ ⟨R.obj Y, ⟨Y, rfl⟩, ψ.1, R.ε.app Y, ψ.2.symm⟩, ?_⟩
  rintro ⟨_, ⟨Z, rfl⟩, a, b, rfl⟩
  refine ⟨⟨a ≫ R.δ.app Z ≫ R.map b, ?_⟩⟩
  simp [Category.assoc, R.counit_naturality]

/-- For a comonad `R`, the associated ideal of `ofPreradical R.ε` equals
`ObjectProperty.idealOf R.toFunctor.essImage`. -/
theorem associatedIdeal_ofPreradical_comonad_eq_essImage (R : Comonad B) :
    (ofPreradical R.ε).associatedIdeal = ObjectProperty.idealOf R.toFunctor.essImage := by
  rw [associatedIdeal_ofPreradical_comonad]
  ext X Y g
  simp only [ObjectProperty.idealOf_iff, CategoryTheory.ObjectProperty.factorsThrough_iff,
    CategoryTheory.ObjectProperty.ofObj_iff]
  refine ⟨fun ⟨_, ⟨Z, rfl⟩, a, b, h⟩ ↦ ⟨R.obj Z, R.toFunctor.obj_mem_essImage Z, a, b, h⟩, ?_⟩
  rintro ⟨_, ⟨Z, ⟨e⟩⟩, a, b, h⟩
  exact ⟨R.obj Z, ⟨Z, rfl⟩, a ≫ e.inv, e.hom ≫ b, by simp [h]⟩

instance isClosedIdeal_associatedIdeal_ofPreradical_comonad (R : Comonad B) :
    MorphismProperty.IsClosedIdeal (ofPreradical R.ε).associatedIdeal := by
  rw [associatedIdeal_ofPreradical_comonad]
  infer_instance

/-- For `adj : C ⊣ U` with `U` fully faithful, `(ofPrecoradical adj.unit).associatedIdeal`
equals `ObjectProperty.idealOf U.essImage`. -/
theorem associatedIdeal_ofPrecoradical_adj {C : B ⥤ A} {U : A ⥤ B} (adj : C ⊣ U)
    [U.Full] [U.Faithful] :
    (ofPrecoradical adj.unit).associatedIdeal = ObjectProperty.idealOf U.essImage := by
  ext X Y g
  simp only [associatedIdeal_iff, ObjectProperty.idealOf_iff,
    CategoryTheory.ObjectProperty.factorsThrough_iff]
  refine ⟨fun ⟨φ⟩ ↦ ⟨U.obj (C.obj X), U.obj_mem_essImage _, adj.unit.app X, φ.1, φ.2.symm⟩, ?_⟩
  rintro ⟨_, ⟨Z, ⟨e⟩⟩, a, b, rfl⟩
  have : IsIso (adj.unit.app (U.obj Z)) := inferInstance
  refine ⟨⟨U.map (C.map (a ≫ e.inv)) ≫ inv (adj.unit.app (U.obj Z)) ≫ e.hom ≫ b, ?_⟩⟩
  have hnat : adj.unit.app X ≫ U.map (C.map (a ≫ e.inv)) =
      (a ≫ e.inv) ≫ adj.unit.app (U.obj Z) := adj.unit_naturality (a ≫ e.inv)
  rw [← Category.assoc, hnat]
  simp

/-- For `adj : C ⊣ U` with `U` fully faithful, the `(ofPrecoradical adj.unit)`-trivial objects
are precisely the essential image of `U`. -/
theorem trivialObj_ofPrecoradical_adj {C : B ⥤ A} {U : A ⥤ B} (adj : C ⊣ U)
    [U.Full] [U.Faithful] :
    (ofPrecoradical adj.unit).trivialObj = U.essImage := by
  ext X
  rw [trivialObj_iff]
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun hX ↦ ?_⟩
  · have hC : C.map (adj.unit.app X) ≫ C.map φ.1 = 𝟙 (C.obj X) := by
      simp [← C.map_comp, φ.2]
    have : IsIso (C.map (adj.unit.app X)) := inferInstance
    have hinv : C.map φ.1 = inv (C.map (adj.unit.app X)) :=
      (IsIso.inv_eq_of_hom_inv_id hC).symm
    have : IsIso (C.map φ.1) := hinv ▸ inferInstance
    have : IsIso (adj.unit.app (U.obj (C.obj X))) := inferInstance
    have hnat : φ.1 ≫ adj.unit.app X = adj.unit.app (U.obj (C.obj X)) ≫ U.map (C.map φ.1) :=
      adj.unit.naturality φ.1
    have : IsIso (φ.1 ≫ adj.unit.app X) := hnat ▸ inferInstance
    have : Epi (adj.unit.app X) := epi_of_epi φ.1 (adj.unit.app X)
    have : IsSplitMono (adj.unit.app X) := ⟨⟨φ.1, φ.2⟩⟩
    have : IsIso (adj.unit.app X) := isIso_of_epi_of_isSplitMono (adj.unit.app X)
    exact adj.mem_essImage_of_unit_isIso X
  · have : IsIso (adj.unit.app X) := (adj.isIso_unit_app_iff_mem_essImage).2 hX
    exact ⟨⟨inv (adj.unit.app X), by simp⟩⟩

/-- For `adj : C ⊣ U` with `U` fully faithful, every `(ofPrecoradical adj.unit)`-trivial
object `X` is left-orthogonal to every `Y : B`. -/
theorem isOrthogonal_of_trivialObj_ofPrecoradical_adj {C : B ⥤ A} {U : A ⥤ B} (adj : C ⊣ U)
    [U.Full] [U.Faithful] {X : B} (hX : (ofPrecoradical adj.unit).trivialObj X) (Y : B) :
    (ofPrecoradical adj.unit).IsOrthogonal X Y := by
  rw [trivialObj_ofPrecoradical_adj adj] at hX
  have : IsIso (adj.unit.app X) := (adj.isIso_unit_app_iff_mem_essImage).2 hX
  exact isOrthogonal_of_unique fun g ↦
    ⟨⟨⟨inv (adj.unit.app X) ≫ g, by simp⟩⟩,
      fun φ ↦ Subtype.ext <| by
        rw [← Category.id_comp φ.1, ← IsIso.inv_hom_id (adj.unit.app X), Category.assoc, φ.2]
        rfl⟩

/-- For `adj : U ⊣ D` with `U` fully faithful, `(ofPreradical adj.counit).associatedIdeal`
equals `ObjectProperty.idealOf U.essImage`. -/
theorem associatedIdeal_ofPreradical_adj {U : A ⥤ B} {D : B ⥤ A} (adj : U ⊣ D)
    [U.Full] [U.Faithful] :
    (ofPreradical adj.counit).associatedIdeal = ObjectProperty.idealOf U.essImage := by
  ext X Y g
  simp only [associatedIdeal_iff, ObjectProperty.idealOf_iff,
    CategoryTheory.ObjectProperty.factorsThrough_iff]
  refine ⟨fun ⟨ψ⟩ ↦ ⟨U.obj (D.obj Y), U.obj_mem_essImage _, ψ.1, adj.counit.app Y, ψ.2.symm⟩, ?_⟩
  rintro ⟨_, ⟨Z, ⟨e⟩⟩, a, b, rfl⟩
  have : IsIso (adj.counit.app (U.obj Z)) := inferInstance
  refine ⟨⟨a ≫ e.inv ≫ inv (adj.counit.app (U.obj Z)) ≫ U.map (D.map (e.hom ≫ b)), ?_⟩⟩
  simp [Category.assoc, adj.counit_naturality]

/-- For `adj : U ⊣ D` with `U` fully faithful, the `(ofPreradical adj.counit)`-trivial objects
are precisely the essential image of `U`. -/
theorem trivialObj_ofPreradical_adj {U : A ⥤ B} {D : B ⥤ A} (adj : U ⊣ D)
    [U.Full] [U.Faithful] :
    (ofPreradical adj.counit).trivialObj = U.essImage := by
  ext Y
  rw [trivialObj_iff]
  refine ⟨fun ⟨ψ⟩ ↦ ?_, fun hY ↦ ?_⟩
  · have hD : D.map ψ.1 ≫ D.map (adj.counit.app Y) = 𝟙 (D.obj Y) := by
      simp [← D.map_comp, ψ.2]
    have : IsIso (D.map (adj.counit.app Y)) := inferInstance
    have hinv : D.map ψ.1 = inv (D.map (adj.counit.app Y)) :=
      (IsIso.inv_eq_of_inv_hom_id hD).symm
    have : IsIso (D.map ψ.1) := hinv ▸ inferInstance
    have : IsIso (adj.counit.app (U.obj (D.obj Y))) := inferInstance
    have hnat : adj.counit.app Y ≫ ψ.1 = U.map (D.map ψ.1) ≫ adj.counit.app (U.obj (D.obj Y)) :=
      (adj.counit.naturality ψ.1).symm
    have : IsIso (adj.counit.app Y ≫ ψ.1) := hnat ▸ inferInstance
    have : Mono (adj.counit.app Y) := mono_of_mono (adj.counit.app Y) ψ.1
    have : IsSplitEpi (adj.counit.app Y) := ⟨⟨ψ.1, ψ.2⟩⟩
    have : IsIso (adj.counit.app Y) := isIso_of_mono_of_isSplitEpi (adj.counit.app Y)
    exact adj.mem_essImage_of_counit_isIso Y
  · have : IsIso (adj.counit.app Y) := (adj.isIso_counit_app_iff_mem_essImage).2 hY
    exact ⟨⟨inv (adj.counit.app Y), by simp⟩⟩

/-- For `adj : U ⊣ D` with `U` fully faithful, every `(ofPreradical adj.counit)`-trivial
object `Y` is right-orthogonal to every `X : B`. -/
theorem isOrthogonal_of_trivialObj_ofPreradical_adj {U : A ⥤ B} {D : B ⥤ A} (adj : U ⊣ D)
    [U.Full] [U.Faithful] (X : B) {Y : B} (hY : (ofPreradical adj.counit).trivialObj Y) :
    (ofPreradical adj.counit).IsOrthogonal X Y := by
  rw [trivialObj_ofPreradical_adj adj] at hY
  have : IsIso (adj.counit.app Y) := (adj.isIso_counit_app_iff_mem_essImage).2 hY
  exact isOrthogonal_of_unique fun g ↦
    ⟨⟨⟨g ≫ inv (adj.counit.app Y), by simp⟩⟩,
      fun ψ ↦ Subtype.ext <| by
        rw [← Category.comp_id ψ.1, ← IsIso.hom_inv_id (adj.counit.app Y), ← Category.assoc, ψ.2]
        rfl⟩
end MonadsAndAdjunctions
end NullhomotopyStructure

/-! ## Two-sided orthogonality in pre-pointed triples and arrow categories -/

namespace Adjunction.Triple
open NullhomotopyStructure
section Orthogonality
universe v₁ v₂ u₁ u₂
variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
variable {C D : B ⥤ A} {U : A ⥤ B} (t : CategoryTheory.Adjunction.Triple C U D)
  [U.Full] [U.Faithful]

/-- In a pre-pointed triple with `U` fully faithful, `(ofPrecoradical t.adj₁.unit).trivialObj`
coincides with `U.essImage`. -/
theorem trivialObj_ofPrecoradical :
    (ofPrecoradical t.adj₁.unit).trivialObj = U.essImage :=
  trivialObj_ofPrecoradical_adj t.adj₁

/-- In a pre-pointed triple with `U` fully faithful, `(ofPreradical t.adj₂.counit).trivialObj`
coincides with `U.essImage`. -/
theorem trivialObj_ofPreradical :
    (ofPreradical t.adj₂.counit).trivialObj = U.essImage :=
  trivialObj_ofPreradical_adj t.adj₂

/-- In a pre-pointed triple with `U` fully faithful,
`(ofBipreradical t.adj₁.unit t.adj₂.counit).trivialObj` coincides with `U.essImage`. -/
theorem trivialObj_ofBipreradical :
    (ofBipreradical t.adj₁.unit t.adj₂.counit).trivialObj = U.essImage :=
  (trivialObj_eq_of_iso (bipreradicalIsoPrecoradical t)).trans (trivialObj_ofPrecoradical t)

/-- In a pre-pointed triple with `U` fully faithful, `(ofPrecoradical t.adj₁.unit).associatedIdeal`
coincides with `ObjectProperty.idealOf U.essImage`. -/
theorem associatedIdeal_ofPrecoradical :
    (ofPrecoradical t.adj₁.unit).associatedIdeal = ObjectProperty.idealOf U.essImage :=
  associatedIdeal_ofPrecoradical_adj t.adj₁

/-- In a pre-pointed triple with `U` fully faithful, `(ofPreradical t.adj₂.counit).associatedIdeal`
coincides with `ObjectProperty.idealOf U.essImage`. -/
theorem associatedIdeal_ofPreradical :
    (ofPreradical t.adj₂.counit).associatedIdeal = ObjectProperty.idealOf U.essImage :=
  associatedIdeal_ofPreradical_adj t.adj₂

/-- In a pre-pointed triple with `U` fully faithful,
`(ofBipreradical t.adj₁.unit t.adj₂.counit).associatedIdeal` coincides with
`ObjectProperty.idealOf U.essImage`. -/
theorem associatedIdeal_ofBipreradical :
    (ofBipreradical t.adj₁.unit t.adj₂.counit).associatedIdeal =
      ObjectProperty.idealOf U.essImage :=
  (associatedIdeal_ofBipreradical_eq_ofPrecoradical t).trans (associatedIdeal_ofPrecoradical t)

/-- Every `(ofPrecoradical t.adj₁.unit)`-trivial object is two-sided orthogonal to every `Y : B`. -/
theorem isOrthogonal_of_trivialObj_ofPrecoradical {X : B}
    (hX : (ofPrecoradical t.adj₁.unit).trivialObj X) (Y : B) :
    (ofPrecoradical t.adj₁.unit).IsOrthogonal X Y ∧
      (ofPrecoradical t.adj₁.unit).IsOrthogonal Y X := by
  refine ⟨isOrthogonal_of_trivialObj_ofPrecoradical_adj t.adj₁ hX Y, ?_⟩
  rw [isOrthogonal_iff_of_iso (precoradicalIsoPreradical t)]
  rw [trivialObj_iff_of_iso (precoradicalIsoPreradical t)] at hX
  exact isOrthogonal_of_trivialObj_ofPreradical_adj t.adj₂ Y hX

/-- Every `(ofPreradical t.adj₂.counit)`-trivial object is two-sided orthogonal to every `Y : B`. -/
theorem isOrthogonal_of_trivialObj_ofPreradical {X : B}
    (hX : (ofPreradical t.adj₂.counit).trivialObj X) (Y : B) :
    (ofPreradical t.adj₂.counit).IsOrthogonal X Y ∧
      (ofPreradical t.adj₂.counit).IsOrthogonal Y X := by
  have hX' := (trivialObj_iff_of_iso (precoradicalIsoPreradical t) X).2 hX
  have h := isOrthogonal_of_trivialObj_ofPrecoradical t hX' Y
  exact ⟨(isOrthogonal_iff_of_iso (precoradicalIsoPreradical t) X Y).1 h.1,
    (isOrthogonal_iff_of_iso (precoradicalIsoPreradical t) Y X).1 h.2⟩

/-- Every `(ofBipreradical t.adj₁.unit t.adj₂.counit)`-trivial object is two-sided orthogonal to
every `Y : B`. -/
theorem isOrthogonal_of_trivialObj_ofBipreradical {X : B}
    (hX : (ofBipreradical t.adj₁.unit t.adj₂.counit).trivialObj X) (Y : B) :
    (ofBipreradical t.adj₁.unit t.adj₂.counit).IsOrthogonal X Y ∧
      (ofBipreradical t.adj₁.unit t.adj₂.counit).IsOrthogonal Y X := by
  have hX' := (trivialObj_iff_of_iso (bipreradicalIsoPrecoradical t) X).1 hX
  have h := isOrthogonal_of_trivialObj_ofPrecoradical t hX' Y
  exact ⟨(isOrthogonal_iff_of_iso (bipreradicalIsoPrecoradical t) X Y).2 h.1,
    (isOrthogonal_iff_of_iso (bipreradicalIsoPrecoradical t) Y X).2 h.2⟩
end Orthogonality
end Adjunction.Triple

namespace Arrow
section PrePointed
universe v u
variable {A : Type u} [Category.{v} A]

/-- An object `x : CategoryTheory.Arrow A` is `(Arrow.nullhomotopyStructure A)`-trivial iff
`IsIso x.hom`. -/
@[simp, grind =]
theorem trivialObj_nullhomotopyStructure_iff {x : CategoryTheory.Arrow A} :
    (nullhomotopyStructure A).trivialObj x ↔ IsIso x.hom := by
  rw [NullhomotopyStructure.trivialObj_iff]
  exact ⟨fun ⟨d⟩ ↦ ⟨⟨d.1, d.2.1, d.2.2⟩⟩, fun _ ↦ ⟨⟨inv x.hom, by simp, by simp⟩⟩⟩

/-- An object `x : CategoryTheory.Arrow A` lies in the essential image of `Arrow.idFunc A` iff
`IsIso x.hom`. -/
@[simp, grind =]
theorem mem_essImage_idFunc_iff {x : CategoryTheory.Arrow A} :
    (idFunc A).essImage x ↔ IsIso x.hom := by
  have h : (idFunc A).essImage x ↔
      (NullhomotopyStructure.ofPrecoradical (rightFuncIdAdj A).unit).trivialObj x := by
    rw [← Adjunction.Triple.trivialObj_ofPrecoradical (adjunctionTriple A)]
    rfl
  rw [h, ← NullhomotopyStructure.trivialObj_eq_of_iso (nullhomotopyStructureIsoPrecoradical A)]
  exact trivialObj_nullhomotopyStructure_iff

/-- An object `x : CategoryTheory.Arrow A` is `(Arrow.associatedIdeal A)`-trivial iff
`IsIso x.hom`. -/
@[grind =]
theorem trivialObj_associatedIdeal_iff {x : CategoryTheory.Arrow A} :
    MorphismProperty.trivialObj (associatedIdeal A) x ↔ IsIso x.hom :=
  trivialObj_nullhomotopyStructure_iff

/-- Every `x : CategoryTheory.Arrow A` with `IsIso x.hom` is two-sided
`(Arrow.nullhomotopyStructure A)`-orthogonal to every `y : CategoryTheory.Arrow A`. -/
theorem isOrthogonal_of_isIso {x : CategoryTheory.Arrow A} (hx : IsIso x.hom)
    (y : CategoryTheory.Arrow A) :
    (nullhomotopyStructure A).IsOrthogonal x y ∧
      (nullhomotopyStructure A).IsOrthogonal y x := by
  have hx' : (nullhomotopyStructure A).trivialObj x := trivialObj_nullhomotopyStructure_iff.2 hx
  rw [NullhomotopyStructure.trivialObj_iff_of_iso (nullhomotopyStructureIsoPrecoradical A)] at hx'
  have h := Adjunction.Triple.isOrthogonal_of_trivialObj_ofPrecoradical (adjunctionTriple A) hx' y
  exact ⟨(NullhomotopyStructure.isOrthogonal_iff_of_iso
      (nullhomotopyStructureIsoPrecoradical A) x y).2 h.1,
    (NullhomotopyStructure.isOrthogonal_iff_of_iso
      (nullhomotopyStructureIsoPrecoradical A) y x).2 h.2⟩
end PrePointed
end Arrow

/-! ## Pre-radical and pre-coradical reconstruction from identity homotopy (co)kernels -/

namespace NullhomotopyStructure
section Reconstruction
universe w v u
variable {B : Type u} [Category.{v} B]

/-- Heterogeneous equality between `Θ.congr h φ` and `φ`. -/
lemma heq_congr'' (Θ : NullhomotopyStructure.{w} B) {X Y : B} {g₁ g₂ : X ⟶ Y}
    (h : g₁ = g₂) (φ : Θ.hom g₁) : HEq (Θ.congr h φ) φ := by subst h; rfl

/-- Congruence for `Θ.whiskerLeft` under heterogeneous equality. -/
lemma heq_wL' (Θ : NullhomotopyStructure.{w} B) {W X Y : B} {f₁ f₂ : W ⟶ X}
    {g₁ g₂ : X ⟶ Y} {φ₁ : Θ.hom g₁} {φ₂ : Θ.hom g₂} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (hφ : HEq φ₁ φ₂) : HEq (Θ.whiskerLeft f₁ φ₁) (Θ.whiskerLeft f₂ φ₂) := by
  subst hf hg; cases eq_of_heq hφ; rfl

/-- Congruence for `Θ.whiskerRight` under heterogeneous equality. -/
lemma heq_wR' (Θ : NullhomotopyStructure.{w} B) {X Y Z : B} {g₁ g₂ : X ⟶ Y}
    {h₁ h₂ : Y ⟶ Z} {φ₁ : Θ.hom g₁} {φ₂ : Θ.hom g₂} (hg : g₁ = g₂) (hφ : HEq φ₁ φ₂)
    (hh : h₁ = h₂) : HEq (Θ.whiskerRight φ₁ h₁) (Θ.whiskerRight φ₂ h₂) := by
  subst hg hh; cases eq_of_heq hφ; rfl

/-- Heterogeneous identity cancellation for `Θ.whiskerLeft`. -/
lemma heq_wL_id' (Θ : NullhomotopyStructure.{w} B) {X Y : B} {g : X ⟶ Y}
    (φ : Θ.hom g) : HEq (Θ.whiskerLeft (𝟙 X) φ) φ :=
  (heq_congr'' Θ (Category.id_comp g) _).symm.trans (by simp)

/-- Heterogeneous identity cancellation for `Θ.whiskerRight`. -/
lemma heq_wR_id' (Θ : NullhomotopyStructure.{w} B) {X Y : B} {g : X ⟶ Y}
    (φ : Θ.hom g) : HEq (Θ.whiskerRight φ (𝟙 Y)) φ :=
  (heq_congr'' Θ (Category.comp_id g) _).symm.trans (by simp)

/-- Heterogeneous composition associativity for `Θ.whiskerLeft`. -/
lemma heq_wL_comp' (Θ : NullhomotopyStructure.{w} B) {V W X Y : B} {g : X ⟶ Y}
    (f' : V ⟶ W) (f : W ⟶ X) (φ : Θ.hom g) :
    HEq (Θ.whiskerLeft (f' ≫ f) φ) (Θ.whiskerLeft f' (Θ.whiskerLeft f φ)) :=
  (heq_congr'' Θ (Category.assoc f' f g) _).symm.trans (by simp)

/-- Heterogeneous composition associativity for `Θ.whiskerRight`. -/
lemma heq_wR_comp' (Θ : NullhomotopyStructure.{w} B) {X Y Z V : B} {g : X ⟶ Y}
    (φ : Θ.hom g) (h : Y ⟶ Z) (h' : Z ⟶ V) :
    HEq (Θ.whiskerRight φ (h ≫ h')) (Θ.whiskerRight (Θ.whiskerRight φ h) h') :=
  (heq_congr'' Θ (Category.assoc g h h').symm _).symm.trans (by simp)

/-- Heterogeneous interchange between `Θ.whiskerLeft` and `Θ.whiskerRight`. -/
lemma heq_wR_wL' (Θ : NullhomotopyStructure.{w} B) {W X Y Z : B} {g : X ⟶ Y}
    (f : W ⟶ X) (φ : Θ.hom g) (h : Y ⟶ Z) :
    HEq (Θ.whiskerRight (Θ.whiskerLeft f φ) h) (Θ.whiskerLeft f (Θ.whiskerRight φ h)) :=
  (heq_congr'' Θ (Category.assoc f g h) _).symm.trans (by simp)

section KernelReconstruction
variable (Θ : NullhomotopyStructure.{w} B)
  (hK : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)), Θ.IsHomotopyKernel n (𝟙 X) ν)

/-- The object part of the chosen `Θ`-homotopy kernel of `𝟙 X`. -/
@[expose] noncomputable def kernelObj (X : B) : B := (hK X).choose

/-- The leg `kernelObj Θ hK X ⟶ X` of the chosen `Θ`-homotopy kernel of `𝟙 X`. -/
@[expose] noncomputable def kernelMor (X : B) : kernelObj Θ hK X ⟶ X := (hK X).choose_spec.choose

/-- The nullhomotopy witnessing `kernelMor Θ hK X ≫ 𝟙 X` for the chosen `Θ`-kernel of `𝟙 X`. -/
@[expose] noncomputable def kernelHom (X : B) : Θ.hom (kernelMor Θ hK X ≫ 𝟙 X) :=
  (hK X).choose_spec.choose_spec.choose

/-- The chosen triple `(kernelObj Θ hK X, kernelMor Θ hK X, kernelHom Θ hK X)` is a `Θ`-kernel of
`𝟙 X`. -/
lemma isHomotopyKernel_kernelMor (X : B) :
    Θ.IsHomotopyKernel (kernelMor Θ hK X) (𝟙 X) (kernelHom Θ hK X) :=
  (hK X).choose_spec.choose_spec.choose_spec

/-- The endofunctor `B ⥤ B` sending `X` to the chosen `Θ`-kernel of `𝟙 X`. -/
@[expose] noncomputable def kernelEndofunctor : B ⥤ B where
  obj X := kernelObj Θ hK X
  map {X Y} g := (isHomotopyKernel_kernelMor Θ hK Y).lift (kernelMor Θ hK X ≫ g)
    (Θ.congr (by simp) (Θ.whiskerRight (kernelHom Θ hK X) g))
  map_id X := ((isHomotopyKernel_kernelMor Θ hK X).eq_lift (by simp) <|
    (heq_wL_id' Θ _).trans <| (heq_wR_id' Θ _).symm.trans
      (heq_congr'' Θ _ _).symm).symm
  map_comp {X Y Z} f g := by
    let Nf := (isHomotopyKernel_kernelMor Θ hK Y).lift (kernelMor Θ hK X ≫ f)
      (Θ.congr (by simp) (Θ.whiskerRight (kernelHom Θ hK X) f))
    let Ng := (isHomotopyKernel_kernelMor Θ hK Z).lift (kernelMor Θ hK Y ≫ g)
      (Θ.congr (by simp) (Θ.whiskerRight (kernelHom Θ hK Y) g))
    refine ((isHomotopyKernel_kernelMor Θ hK Z).eq_lift (f := kernelMor Θ hK X ≫ f ≫ g)
      (f' := Nf ≫ Ng) (by
        rw [Category.assoc, (isHomotopyKernel_kernelMor Θ hK Z).lift_comp, ← Category.assoc,
          (isHomotopyKernel_kernelMor Θ hK Y).lift_comp, Category.assoc]) ?_).symm
    have h1 := (heq_wL_comp' Θ Nf Ng (kernelHom Θ hK Z)).trans <|
      heq_wL' Θ rfl (by simp [Ng]) ((isHomotopyKernel_kernelMor Θ hK Z).heq_whiskerLeft_lift _ _)
    have h2 := h1.trans <| (heq_wL' Θ rfl (by simp) (heq_congr'' Θ _ _)).trans
      (heq_wR_wL' Θ Nf (kernelHom Θ hK Y) g).symm
    have h3 := h2.trans <| heq_wR' Θ (by simp [Nf])
      (((isHomotopyKernel_kernelMor Θ hK Y).heq_whiskerLeft_lift _ _).trans (heq_congr'' Θ _ _)) rfl
    exact h3.trans <| (heq_wR_comp' Θ _ f g).symm.trans (heq_congr'' Θ _ _).symm

/-- Object action of `kernelEndofunctor Θ hK`. -/
@[simp]
lemma kernelEndofunctor_obj (X : B) : (kernelEndofunctor Θ hK).obj X = kernelObj Θ hK X := rfl

/-- Morphism action of `kernelEndofunctor Θ hK`. -/
@[simp]
lemma kernelEndofunctor_map {X Y : B} (g : X ⟶ Y) :
    (kernelEndofunctor Θ hK).map g =
      (isHomotopyKernel_kernelMor Θ hK Y).lift (kernelMor Θ hK X ≫ g)
        (Θ.congr (by simp) (Θ.whiskerRight (kernelHom Θ hK X) g)) := rfl

/-- The canonical pre-radical `kernelEndofunctor Θ hK ⟶ 𝟭 B` whose components are the chosen
`Θ`-kernel legs of `𝟙 X`. -/
@[expose] noncomputable def kernelPreradical : kernelEndofunctor Θ hK ⟶ 𝟭 B where
  app X := kernelMor Θ hK X
  naturality _ _ _ := (isHomotopyKernel_kernelMor Θ hK _).lift_comp _ _

/-- Component of `kernelPreradical Θ hK` at `X`. -/
@[simp]
lemma kernelPreradical_app (X : B) : (kernelPreradical Θ hK).app X = kernelMor Θ hK X := rfl

/-- Every component `(kernelPreradical Θ hK).app X` forms a `Θ`-homotopy kernel of `𝟙 X` with
witness `kernelHom Θ hK X`. -/
theorem isHomotopyKernel_kernelPreradical_app (X : B) :
    ∃ ν : Θ.hom ((kernelPreradical Θ hK).app X ≫ 𝟙 X),
      Θ.IsHomotopyKernel ((kernelPreradical Θ hK).app X) (𝟙 X) ν :=
  ⟨kernelHom Θ hK X, isHomotopyKernel_kernelMor Θ hK X⟩

/-- Any two choices of identity `Θ`-kernels yield naturally isomorphic kernel endofunctors
compatibly with their pre-radicals. -/
@[expose] noncomputable def kernelEndofunctorIso
    (hK₁ hK₂ : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)),
      Θ.IsHomotopyKernel n (𝟙 X) ν) :
    kernelEndofunctor Θ hK₁ ≅ kernelEndofunctor Θ hK₂ :=
  NatIso.ofComponents
    (fun X ↦ (isHomotopyKernel_kernelMor Θ hK₁ X).uniqueIso (isHomotopyKernel_kernelMor Θ hK₂ X))
    (fun {X Y} g ↦ (isHomotopyKernel_kernelMor Θ hK₂ Y).hom_ext (by
        simp [IsHomotopyKernel.uniqueIso_hom_comp_assoc]) <| by
      let hn₁X := isHomotopyKernel_kernelMor Θ hK₁ X
      let hn₂X := isHomotopyKernel_kernelMor Θ hK₂ X
      let hn₁Y := isHomotopyKernel_kernelMor Θ hK₁ Y
      let hn₂Y := isHomotopyKernel_kernelMor Θ hK₂ Y
      have hL1 := (heq_wL_comp' Θ ((kernelEndofunctor Θ hK₁).map g)
          (hn₁Y.uniqueIso hn₂Y).hom (kernelHom Θ hK₂ Y)).trans <|
        heq_wL' Θ rfl (by simp [hn₁Y.uniqueIso_hom_comp hn₂Y])
          (hn₁Y.heq_whiskerLeft_uniqueIso_hom hn₂Y)
      have hL2 := hL1.trans <|
        (hn₁Y.heq_whiskerLeft_lift (kernelMor Θ hK₁ X ≫ g) _).trans (heq_congr'' Θ _ _)
      have hR1 := (heq_wL_comp' Θ (hn₁X.uniqueIso hn₂X).hom
          ((kernelEndofunctor Θ hK₂).map g) (kernelHom Θ hK₂ Y)).trans <|
        heq_wL' Θ rfl (by simp) (hn₂Y.heq_whiskerLeft_lift (kernelMor Θ hK₂ X ≫ g) _)
      have hR2 := hR1.trans <| (heq_wL' Θ rfl (by simp) (heq_congr'' Θ _ _)).trans <|
        (heq_wR_wL' Θ (hn₁X.uniqueIso hn₂X).hom (kernelHom Θ hK₂ X) g).symm.trans <|
        heq_wR' Θ (by simp [hn₁X.uniqueIso_hom_comp hn₂X])
          (hn₁X.heq_whiskerLeft_uniqueIso_hom hn₂X) rfl
      exact hL2.trans hR2.symm)

@[reassoc]
lemma kernelEndofunctorIso_hom_comp
    (hK₁ hK₂ : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)),
      Θ.IsHomotopyKernel n (𝟙 X) ν) (X : B) :
    (kernelEndofunctorIso Θ hK₁ hK₂).hom.app X ≫ (kernelPreradical Θ hK₂).app X =
      (kernelPreradical Θ hK₁).app X :=
  (isHomotopyKernel_kernelMor Θ hK₁ X).uniqueIso_hom_comp (isHomotopyKernel_kernelMor Θ hK₂ X)

/-- Pointwise equivalence `(ofPreradical (kernelPreradical Θ hK)).hom g ≃ Θ.hom g`. -/
@[expose] noncomputable def ofPreradicalKernelEquiv {X Y : B} (g : X ⟶ Y) :
    (ofPreradical (kernelPreradical Θ hK)).hom g ≃ Θ.hom g where
  toFun ψ := Θ.congr (by rw [Category.comp_id]; exact ψ.2)
    (Θ.whiskerLeft ψ.1 (kernelHom Θ hK Y))
  invFun lam :=
    ⟨(isHomotopyKernel_kernelMor Θ hK Y).lift g (Θ.congr (Category.comp_id g).symm lam),
      (isHomotopyKernel_kernelMor Θ hK Y).lift_comp _ _⟩
  left_inv ψ := Subtype.ext <| ((isHomotopyKernel_kernelMor Θ hK Y).eq_lift ψ.2 <|
    (heq_congr'' Θ _ _).symm.trans (heq_congr'' Θ _ _).symm).symm
  right_inv lam := (Θ.congr_eq_iff_heq _).2 <|
    ((isHomotopyKernel_kernelMor Θ hK Y).heq_whiskerLeft_lift g _).trans (heq_congr'' Θ _ _)

/-- Whiskering compatibility for `ofPreradicalKernelEquiv`. -/
lemma ofPreradicalKernelEquiv_whisker {W X Y Z : B} {g : X ⟶ Y} (f : W ⟶ X)
    (ψ : (ofPreradical (kernelPreradical Θ hK)).hom g) (h : Y ⟶ Z) :
    ofPreradicalKernelEquiv Θ hK (f ≫ g ≫ h)
        ((ofPreradical (kernelPreradical Θ hK)).whisker f ψ h) =
      Θ.whisker f (ofPreradicalKernelEquiv Θ hK g ψ) h := by
  refine eq_of_heq ?_
  have h0 : HEq (ofPreradicalKernelEquiv Θ hK (f ≫ g ≫ h)
      ((ofPreradical (kernelPreradical Θ hK)).whisker f ψ h))
      (Θ.whiskerLeft (f ≫ ψ.1 ≫ (kernelEndofunctor Θ hK).map h) (kernelHom Θ hK Z)) :=
    heq_congr'' Θ _ _
  have h1 := h0.trans <|
    (heq_wL_comp' Θ f (ψ.1 ≫ (kernelEndofunctor Θ hK).map h) (kernelHom Θ hK Z)).trans <|
      heq_wL' Θ rfl (by simp [Category.assoc]) <|
        (heq_wL_comp' Θ ψ.1 ((kernelEndofunctor Θ hK).map h) _).trans <|
          heq_wL' Θ rfl (by simp) ((isHomotopyKernel_kernelMor Θ hK Z).heq_whiskerLeft_lift _ _)
  have h2 := h1.trans <| heq_wL' Θ rfl (by simp [Category.assoc]) <|
    (heq_wL' Θ rfl (by simp) (heq_congr'' Θ _ _)).trans
      (heq_wR_wL' Θ ψ.1 (kernelHom Θ hK Y) h).symm
  have hcongr : HEq (Θ.whiskerLeft ψ.1 (kernelHom Θ hK Y))
      (ofPreradicalKernelEquiv Θ hK g ψ) :=
    (heq_congr'' Θ (by rw [Category.comp_id]; exact ψ.2)
      (Θ.whiskerLeft ψ.1 (kernelHom Θ hK Y))).symm
  have h3 := h2.trans <| heq_wL' Θ rfl (by simpa using congrArg (· ≫ h) ψ.2) <|
    heq_wR' Θ (by simpa using ψ.2) hcongr rfl
  exact h3.trans (heq_of_eq (Θ.whisker_eq_whiskerLeft_whiskerRight f _ h).symm)

/-- For `Θ : NullhomotopyStructure.{v} B`, `ofPreradical (kernelPreradical Θ hK) ≅ Θ`. -/
@[expose] noncomputable def ofPreradicalKernelIso (Θ : NullhomotopyStructure.{v} B)
    (hK : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)), Θ.IsHomotopyKernel n (𝟙 X) ν) :
    ofPreradical (kernelPreradical Θ hK) ≅ Θ :=
  isoOfEquiv (fun _ _ g ↦ ofPreradicalKernelEquiv Θ hK g)
    (fun _ _ _ _ _ f ψ h ↦ ofPreradicalKernelEquiv_whisker Θ hK f ψ h)

/-- For any universe `w`, `(ofPreradical (kernelPreradical Θ hK)).ulift.{w} ≅ Θ.ulift.{v}`. -/
@[expose] noncomputable def ofPreradicalKernelUliftIso :
    (ofPreradical (kernelPreradical Θ hK)).ulift.{w} ≅ Θ.ulift.{v} :=
  isoOfEquiv
    (fun _ _ g ↦ Equiv.ulift.trans ((ofPreradicalKernelEquiv Θ hK g).trans Equiv.ulift.symm))
    (fun _ _ _ _ _ f ψ h ↦ ULift.ext (ofPreradicalKernelEquiv_whisker Θ hK f ψ.down h))
end KernelReconstruction

section CokernelReconstruction
variable (Θ : NullhomotopyStructure.{w} B)
  (hQ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)), Θ.IsHomotopyCokernel (𝟙 X) q θ)

/-- The object part of the chosen `Θ`-homotopy cokernel of `𝟙 X`. -/
@[expose] noncomputable def cokernelObj (X : B) : B := (hQ X).choose

/-- The leg `X ⟶ cokernelObj Θ hQ X` of the chosen `Θ`-homotopy cokernel of `𝟙 X`. -/
@[expose] noncomputable def cokernelMor (X : B) : X ⟶ cokernelObj Θ hQ X :=
  (hQ X).choose_spec.choose

/-- The nullhomotopy witnessing `𝟙 X ≫ cokernelMor Θ hQ X` for the chosen `Θ`-cokernel of
`𝟙 X`. -/
@[expose] noncomputable def cokernelHom (X : B) : Θ.hom (𝟙 X ≫ cokernelMor Θ hQ X) :=
  (hQ X).choose_spec.choose_spec.choose

/-- The chosen triple `(cokernelObj Θ hQ X, cokernelMor Θ hQ X, cokernelHom Θ hQ X)` is a
`Θ`-cokernel of `𝟙 X`. -/
lemma isHomotopyCokernel_cokernelMor (X : B) :
    Θ.IsHomotopyCokernel (𝟙 X) (cokernelMor Θ hQ X) (cokernelHom Θ hQ X) :=
  (hQ X).choose_spec.choose_spec.choose_spec

/-- The endofunctor `B ⥤ B` sending `X` to the chosen `Θ`-cokernel of `𝟙 X`. -/
@[expose] noncomputable def cokernelEndofunctor : B ⥤ B where
  obj X := cokernelObj Θ hQ X
  map {X Y} g := (isHomotopyCokernel_cokernelMor Θ hQ X).desc (g ≫ cokernelMor Θ hQ Y)
    (Θ.congr (by simp) (Θ.whiskerLeft g (cokernelHom Θ hQ Y)))
  map_id X := ((isHomotopyCokernel_cokernelMor Θ hQ X).eq_desc (by simp) <|
    (heq_wR_id' Θ _).trans <| (heq_wL_id' Θ _).symm.trans
      (heq_congr'' Θ _ _).symm).symm
  map_comp {X Y Z} f g := by
    let Qf := (isHomotopyCokernel_cokernelMor Θ hQ X).desc (f ≫ cokernelMor Θ hQ Y)
      (Θ.congr (by simp) (Θ.whiskerLeft f (cokernelHom Θ hQ Y)))
    let Qg := (isHomotopyCokernel_cokernelMor Θ hQ Y).desc (g ≫ cokernelMor Θ hQ Z)
      (Θ.congr (by simp) (Θ.whiskerLeft g (cokernelHom Θ hQ Z)))
    refine ((isHomotopyCokernel_cokernelMor Θ hQ X).eq_desc (h := (f ≫ g) ≫ cokernelMor Θ hQ Z)
      (h' := Qf ≫ Qg) (by
        rw [← Category.assoc]
        simp only [Qf, Qg, IsHomotopyCokernel.comp_desc, Category.assoc])
      ?_).symm
    have h1 := (heq_wR_comp' Θ (cokernelHom Θ hQ X) Qf Qg).trans <|
      heq_wR' Θ (by simp [Qf])
        ((isHomotopyCokernel_cokernelMor Θ hQ X).heq_whiskerRight_desc (f ≫ cokernelMor Θ hQ Y) _)
        rfl
    have h2 := h1.trans <| (heq_wR' Θ (by simp) (heq_congr'' Θ _ _) rfl).trans
      (heq_wR_wL' Θ f (cokernelHom Θ hQ Y) Qg)
    have h3 := h2.trans <| heq_wL' Θ rfl (by simp [Qg])
      (((isHomotopyCokernel_cokernelMor Θ hQ Y).heq_whiskerRight_desc
        (g ≫ cokernelMor Θ hQ Z) _).trans (heq_congr'' Θ _ _))
    exact h3.trans <| (heq_wL_comp' Θ f g _).symm.trans (heq_congr'' Θ _ _).symm

/-- Object action of `cokernelEndofunctor Θ hQ`. -/
@[simp]
lemma cokernelEndofunctor_obj (X : B) : (cokernelEndofunctor Θ hQ).obj X = cokernelObj Θ hQ X := rfl

/-- Morphism action of `cokernelEndofunctor Θ hQ`. -/
@[simp]
lemma cokernelEndofunctor_map {X Y : B} (g : X ⟶ Y) :
    (cokernelEndofunctor Θ hQ).map g =
      (isHomotopyCokernel_cokernelMor Θ hQ X).desc (g ≫ cokernelMor Θ hQ Y)
        (Θ.congr (by simp) (Θ.whiskerLeft g (cokernelHom Θ hQ Y))) := rfl

/-- The canonical pre-coradical `𝟭 B ⟶ cokernelEndofunctor Θ hQ` whose components are the chosen
`Θ`-cokernel legs of `𝟙 X`. -/
@[expose] noncomputable def cokernelPrecoradical : 𝟭 B ⟶ cokernelEndofunctor Θ hQ where
  app X := cokernelMor Θ hQ X
  naturality _ _ _ := ((isHomotopyCokernel_cokernelMor Θ hQ _).comp_desc _ _).symm

/-- Component of `cokernelPrecoradical Θ hQ` at `X`. -/
@[simp]
lemma cokernelPrecoradical_app (X : B) : (cokernelPrecoradical Θ hQ).app X = cokernelMor Θ hQ X :=
  rfl

/-- Every component `(cokernelPrecoradical Θ hQ).app X` forms a `Θ`-homotopy cokernel of `𝟙 X`
with witness `cokernelHom Θ hQ X`. -/
theorem isHomotopyCokernel_cokernelPrecoradical_app (X : B) :
    ∃ θ : Θ.hom (𝟙 X ≫ (cokernelPrecoradical Θ hQ).app X),
      Θ.IsHomotopyCokernel (𝟙 X) ((cokernelPrecoradical Θ hQ).app X) θ :=
  ⟨cokernelHom Θ hQ X, isHomotopyCokernel_cokernelMor Θ hQ X⟩

/-- Any two choices of identity `Θ`-cokernels yield naturally isomorphic cokernel endofunctors
compatibly with their pre-coradicals. -/
@[expose] noncomputable def cokernelEndofunctorIso
    (hQ₁ hQ₂ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsHomotopyCokernel (𝟙 X) q θ) :
    cokernelEndofunctor Θ hQ₁ ≅ cokernelEndofunctor Θ hQ₂ :=
  NatIso.ofComponents
    (fun X ↦ (isHomotopyCokernel_cokernelMor Θ hQ₁ X).uniqueIso
      (isHomotopyCokernel_cokernelMor Θ hQ₂ X))
    (fun {X Y} g ↦ (isHomotopyCokernel_cokernelMor Θ hQ₁ X).hom_ext (by
        simp [IsHomotopyCokernel.comp_uniqueIso_hom_assoc]) <| by
      let hc₁X := isHomotopyCokernel_cokernelMor Θ hQ₁ X
      let hc₁Y := isHomotopyCokernel_cokernelMor Θ hQ₁ Y
      let hc₂Y := isHomotopyCokernel_cokernelMor Θ hQ₂ Y
      have hL1 := (heq_wR_comp' Θ (cokernelHom Θ hQ₁ X) ((cokernelEndofunctor Θ hQ₁).map g)
          (hc₁Y.uniqueIso hc₂Y).hom).trans <|
        heq_wR' Θ (by simp [hc₁X.comp_desc])
          (hc₁X.heq_whiskerRight_desc (g ≫ cokernelMor Θ hQ₁ Y) _) rfl
      have hL2 := hL1.trans <| (heq_wR' Θ (by simp) (heq_congr'' Θ _ _) rfl).trans <|
        (heq_wR_wL' Θ g (cokernelHom Θ hQ₁ Y) (hc₁Y.uniqueIso hc₂Y).hom).trans <|
        heq_wL' Θ rfl (by simp [hc₁Y.comp_uniqueIso_hom hc₂Y])
          (hc₁Y.heq_whiskerRight_uniqueIso_hom hc₂Y)
      let hc₂X := isHomotopyCokernel_cokernelMor Θ hQ₂ X
      have hR1 := (heq_wR_comp' Θ (cokernelHom Θ hQ₁ X) (hc₁X.uniqueIso hc₂X).hom
          ((cokernelEndofunctor Θ hQ₂).map g)).trans <|
        heq_wR' Θ (by simp [hc₁X.comp_uniqueIso_hom hc₂X])
          (hc₁X.heq_whiskerRight_uniqueIso_hom hc₂X) rfl
      have hR2 := hR1.trans <|
        (hc₂X.heq_whiskerRight_desc (g ≫ cokernelMor Θ hQ₂ Y) _).trans (heq_congr'' Θ _ _)
      exact hL2.trans hR2.symm)

@[reassoc]
lemma comp_cokernelEndofunctorIso_hom
    (hQ₁ hQ₂ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsHomotopyCokernel (𝟙 X) q θ) (X : B) :
    (cokernelPrecoradical Θ hQ₁).app X ≫ (cokernelEndofunctorIso Θ hQ₁ hQ₂).hom.app X =
      (cokernelPrecoradical Θ hQ₂).app X :=
  (isHomotopyCokernel_cokernelMor Θ hQ₁ X).comp_uniqueIso_hom
    (isHomotopyCokernel_cokernelMor Θ hQ₂ X)

/-- Pointwise equivalence `(ofPrecoradical (cokernelPrecoradical Θ hQ)).hom g ≃ Θ.hom g`. -/
@[expose] noncomputable def ofPrecoradicalCokernelEquiv {X Y : B} (g : X ⟶ Y) :
    (ofPrecoradical (cokernelPrecoradical Θ hQ)).hom g ≃ Θ.hom g where
  toFun φ := Θ.congr (by rw [Category.id_comp]; exact φ.2)
    (Θ.whiskerRight (cokernelHom Θ hQ X) φ.1)
  invFun lam :=
    ⟨(isHomotopyCokernel_cokernelMor Θ hQ X).desc g (Θ.congr (Category.id_comp g).symm lam),
      (isHomotopyCokernel_cokernelMor Θ hQ X).comp_desc _ _⟩
  left_inv φ := Subtype.ext <| ((isHomotopyCokernel_cokernelMor Θ hQ X).eq_desc φ.2 <|
    (heq_congr'' Θ _ _).symm.trans (heq_congr'' Θ _ _).symm).symm
  right_inv lam := (Θ.congr_eq_iff_heq _).2 <|
    ((isHomotopyCokernel_cokernelMor Θ hQ X).heq_whiskerRight_desc g _).trans (heq_congr'' Θ _ _)

/-- Whiskering compatibility for `ofPrecoradicalCokernelEquiv`. -/
lemma ofPrecoradicalCokernelEquiv_whisker {W X Y Z : B} {g : X ⟶ Y} (f : W ⟶ X)
    (φ : (ofPrecoradical (cokernelPrecoradical Θ hQ)).hom g) (h : Y ⟶ Z) :
    ofPrecoradicalCokernelEquiv Θ hQ (f ≫ g ≫ h)
        ((ofPrecoradical (cokernelPrecoradical Θ hQ)).whisker f φ h) =
      Θ.whisker f (ofPrecoradicalCokernelEquiv Θ hQ g φ) h := by
  refine eq_of_heq ?_
  have h0 : HEq (ofPrecoradicalCokernelEquiv Θ hQ (f ≫ g ≫ h)
      ((ofPrecoradical (cokernelPrecoradical Θ hQ)).whisker f φ h))
      (Θ.whiskerRight (cokernelHom Θ hQ W) ((cokernelEndofunctor Θ hQ).map f ≫ φ.1 ≫ h)) :=
    heq_congr'' Θ _ _
  have h1 := h0.trans <|
    (heq_wR_comp' Θ (cokernelHom Θ hQ W) ((cokernelEndofunctor Θ hQ).map f) (φ.1 ≫ h)).trans <|
      heq_wR' Θ (by simp)
        ((isHomotopyCokernel_cokernelMor Θ hQ W).heq_whiskerRight_desc _ _) rfl
  have h2 := h1.trans <| (heq_wR' Θ (by simp) (heq_congr'' Θ _ _) rfl).trans
    (heq_wR_wL' Θ f (cokernelHom Θ hQ X) (φ.1 ≫ h))
  have hcongr : HEq (Θ.whiskerRight (cokernelHom Θ hQ X) φ.1)
      (ofPrecoradicalCokernelEquiv Θ hQ g φ) :=
    (heq_congr'' Θ (by rw [Category.id_comp]; exact φ.2)
      (Θ.whiskerRight (cokernelHom Θ hQ X) φ.1)).symm
  have h3 := h2.trans <| heq_wL' Θ rfl (by simpa using congrArg (· ≫ h) φ.2) <|
    (heq_wR_comp' Θ (cokernelHom Θ hQ X) φ.1 h).trans <|
      heq_wR' Θ (by simpa using φ.2) hcongr rfl
  exact h3.trans (heq_of_eq (Θ.whisker_eq_whiskerLeft_whiskerRight f _ h).symm)

/-- For `Θ : NullhomotopyStructure.{v} B`, `ofPrecoradical (cokernelPrecoradical Θ hQ) ≅ Θ`. -/
@[expose] noncomputable def ofPrecoradicalCokernelIso (Θ : NullhomotopyStructure.{v} B)
    (hQ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)), Θ.IsHomotopyCokernel (𝟙 X) q θ) :
    ofPrecoradical (cokernelPrecoradical Θ hQ) ≅ Θ :=
  isoOfEquiv (fun _ _ g ↦ ofPrecoradicalCokernelEquiv Θ hQ g)
    (fun _ _ _ _ _ f φ h ↦ ofPrecoradicalCokernelEquiv_whisker Θ hQ f φ h)

/-- For any universe `w`, `(ofPrecoradical (cokernelPrecoradical Θ hQ)).ulift.{w} ≅ Θ.ulift.{v}`.
-/
@[expose] noncomputable def ofPrecoradicalCokernelUliftIso :
    (ofPrecoradical (cokernelPrecoradical Θ hQ)).ulift.{w} ≅ Θ.ulift.{v} :=
  isoOfEquiv
    (fun _ _ g ↦ Equiv.ulift.trans ((ofPrecoradicalCokernelEquiv Θ hQ g).trans Equiv.ulift.symm))
    (fun _ _ _ _ _ f φ h ↦ ULift.ext (ofPrecoradicalCokernelEquiv_whisker Θ hQ f φ.down h))
end CokernelReconstruction
end Reconstruction

/-! ## Intrinsic characterization of pre-pointed categories -/

section PrepointedCharacterization
universe w v u
variable {B : Type u} [Category.{v} B]

/-- Forget strength of strong `Θ`-kernels of identities. -/
lemma exists_isHomotopyKernel_of_strong (Θ : NullhomotopyStructure.{w} B)
    (hK : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)),
      Θ.IsStrongHomotopyKernel n (𝟙 X) ν) :
    ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)), Θ.IsHomotopyKernel n (𝟙 X) ν :=
  fun X ↦ let ⟨N, n, ν, hs⟩ := hK X; ⟨N, n, ν, hs.1⟩

/-- Forget strength of strong `Θ`-cokernels of identities. -/
lemma exists_isHomotopyCokernel_of_strong (Θ : NullhomotopyStructure.{w} B)
    (hQ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsStrongHomotopyCokernel (𝟙 X) q θ) :
    ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)), Θ.IsHomotopyCokernel (𝟙 X) q θ :=
  fun X ↦ let ⟨Q, q, θ, hs⟩ := hQ X; ⟨Q, q, θ, hs.1⟩

/-- Every `cokernelObj` of a strong `Θ`-cokernel of `𝟙 X` is `Θ`-trivial. -/
lemma trivialObj_cokernelObj (Θ : NullhomotopyStructure.{w} B)
    (hQ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsStrongHomotopyCokernel (𝟙 X) q θ) (X : B) :
    Θ.trivialObj ((cokernelEndofunctor Θ (exists_isHomotopyCokernel_of_strong Θ hQ)).obj X) := by
  obtain ⟨_, _, _, hs⟩ := hQ X
  exact IsHomotopyCokernel.trivialObj_of_isStrong_of_isIso
    (IsStrongHomotopyCokernel.of_isHomotopyCokernel
      (isHomotopyCokernel_cokernelMor Θ (exists_isHomotopyCokernel_of_strong Θ hQ) X) hs)

/-- Every `kernelObj` of a strong `Θ`-kernel of `𝟙 X` is `Θ`-trivial. -/
lemma trivialObj_kernelObj (Θ : NullhomotopyStructure.{w} B)
    (hK : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)),
      Θ.IsStrongHomotopyKernel n (𝟙 X) ν) (X : B) :
    Θ.trivialObj ((kernelEndofunctor Θ (exists_isHomotopyKernel_of_strong Θ hK)).obj X) := by
  obtain ⟨_, _, _, hs⟩ := hK X
  exact IsHomotopyKernel.trivialObj_of_isStrong_of_isIso
    (IsStrongHomotopyKernel.of_isHomotopyKernel
      (isHomotopyKernel_kernelMor Θ (exists_isHomotopyKernel_of_strong Θ hK) X) hs)

/-- Left reflection adjunction `reflectorFunctor ⊣ Θ.trivialObj.ι` from strong `Θ`-cokernels of
identities and right orthogonality `X ⊥ A` for `Θ`-trivial `A`. -/
@[expose] noncomputable def cokernelAdjunction (Θ : NullhomotopyStructure.{w} B)
    (hQ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsStrongHomotopyCokernel (𝟙 X) q θ)
    (hOR : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal X A) :
    Θ.trivialObj.lift (cokernelEndofunctor Θ (exists_isHomotopyCokernel_of_strong Θ hQ))
        (trivialObj_cokernelObj Θ hQ) ⊣ Θ.trivialObj.ι where
  unit := cokernelPrecoradical Θ (exists_isHomotopyCokernel_of_strong Θ hQ)
  counit :=
    { app A := CategoryTheory.ObjectProperty.homMk
        ((isHomotopyCokernel_cokernelMor Θ (exists_isHomotopyCokernel_of_strong Θ hQ) A.obj).desc
          (𝟙 A.obj) (Θ.congr (Category.comp_id _).symm
            (Classical.choice ((Θ.trivialObj_iff _).1 A.property))))
      naturality {A A'} f := by
        apply CategoryTheory.ObjectProperty.hom_ext
        let hQ' := exists_isHomotopyCokernel_of_strong Θ hQ
        let dA := (isHomotopyCokernel_cokernelMor Θ hQ' A.obj).desc (𝟙 A.obj)
          (Θ.congr (Category.comp_id _).symm (Classical.choice ((Θ.trivialObj_iff _).1 A.property)))
        let dA' := (isHomotopyCokernel_cokernelMor Θ hQ' A'.obj).desc (𝟙 A'.obj)
          (Θ.congr (Category.comp_id _).symm
            (Classical.choice ((Θ.trivialObj_iff _).1 A'.property)))
        change (cokernelEndofunctor Θ hQ').map f.hom ≫ dA' = dA ≫ f.hom
        refine (isHomotopyCokernel_cokernelMor Θ hQ' A.obj).hom_ext_congr ?_ ?_
        · dsimp only [cokernelEndofunctor, dA, dA']
          simp only [IsHomotopyCokernel.comp_desc_assoc, Category.assoc,
            IsHomotopyCokernel.comp_desc, Category.comp_id, Category.id_comp]
        · exact ((hOR A'.property _).2).elim _ _ }
  left_triangle_components X := by
    apply CategoryTheory.ObjectProperty.hom_ext
    let hQ' := exists_isHomotopyCokernel_of_strong Θ hQ
    let dQ := (isHomotopyCokernel_cokernelMor Θ hQ' (cokernelObj Θ hQ' X)).desc
      (𝟙 (cokernelObj Θ hQ' X)) (Θ.congr (Category.comp_id _).symm
        (Classical.choice ((Θ.trivialObj_iff _).1 (trivialObj_cokernelObj Θ hQ X))))
    change (cokernelEndofunctor Θ hQ').map (cokernelMor Θ hQ' X) ≫ dQ = 𝟙 (cokernelObj Θ hQ' X)
    refine (isHomotopyCokernel_cokernelMor Θ hQ' X).hom_ext_congr ?_ ?_
    · dsimp only [cokernelEndofunctor, dQ]
      simp only [IsHomotopyCokernel.comp_desc_assoc, Category.assoc,
        IsHomotopyCokernel.comp_desc, Category.comp_id]
    · exact ((hOR (trivialObj_cokernelObj Θ hQ X) _).2).elim _ _
  right_triangle_components A :=
    (isHomotopyCokernel_cokernelMor Θ
      (exists_isHomotopyCokernel_of_strong Θ hQ) A.obj).comp_desc _ _

/-- Under strong `Θ`-cokernels of identities and right orthogonality onto `Θ.trivialObj`, the full
inclusion `Θ.trivialObj.ι` is `Reflective`. -/
@[expose, instance_reducible]
noncomputable def reflectiveTrivialObj (Θ : NullhomotopyStructure.{w} B)
    (hQ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsStrongHomotopyCokernel (𝟙 X) q θ)
    (hOR : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal X A) :
    Reflective Θ.trivialObj.ι where
  L := Θ.trivialObj.lift (cokernelEndofunctor Θ (exists_isHomotopyCokernel_of_strong Θ hQ))
    (trivialObj_cokernelObj Θ hQ)
  adj := cokernelAdjunction Θ hQ hOR

/-- Right coreflection adjunction `Θ.trivialObj.ι ⊣ coreflectorFunctor` from strong `Θ`-kernels of
identities and left orthogonality `A ⊥ X` for `Θ`-trivial `A`. -/
@[expose] noncomputable def kernelAdjunction (Θ : NullhomotopyStructure.{w} B)
    (hK : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)),
      Θ.IsStrongHomotopyKernel n (𝟙 X) ν)
    (hOL : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal A X) :
    Θ.trivialObj.ι ⊣ Θ.trivialObj.lift
      (kernelEndofunctor Θ (exists_isHomotopyKernel_of_strong Θ hK))
      (trivialObj_kernelObj Θ hK) where
  unit :=
    { app A := CategoryTheory.ObjectProperty.homMk
        ((isHomotopyKernel_kernelMor Θ (exists_isHomotopyKernel_of_strong Θ hK) A.obj).lift
          (𝟙 A.obj) (Θ.congr (Category.id_comp _).symm
            (Classical.choice ((Θ.trivialObj_iff _).1 A.property))))
      naturality {A A'} f := by
        apply CategoryTheory.ObjectProperty.hom_ext
        let hK' := exists_isHomotopyKernel_of_strong Θ hK
        let lA := (isHomotopyKernel_kernelMor Θ hK' A.obj).lift (𝟙 A.obj)
          (Θ.congr (Category.id_comp _).symm (Classical.choice ((Θ.trivialObj_iff _).1 A.property)))
        let lA' := (isHomotopyKernel_kernelMor Θ hK' A'.obj).lift (𝟙 A'.obj)
          (Θ.congr (Category.id_comp _).symm
            (Classical.choice ((Θ.trivialObj_iff _).1 A'.property)))
        change f.hom ≫ lA' = lA ≫ (kernelEndofunctor Θ hK').map f.hom
        refine (isHomotopyKernel_kernelMor Θ hK' A'.obj).hom_ext_congr ?_ ?_
        · dsimp only [kernelEndofunctor, lA, lA']
          simp only [Category.assoc, IsHomotopyKernel.lift_comp, IsHomotopyKernel.lift_comp_assoc,
            Category.comp_id, Category.id_comp]
        · exact ((hOL A.property _).2).elim _ _ }
  counit := kernelPreradical Θ (exists_isHomotopyKernel_of_strong Θ hK)
  left_triangle_components A :=
    (isHomotopyKernel_kernelMor Θ
      (exists_isHomotopyKernel_of_strong Θ hK) A.obj).lift_comp _ _
  right_triangle_components X := by
    apply CategoryTheory.ObjectProperty.hom_ext
    let hK' := exists_isHomotopyKernel_of_strong Θ hK
    let lN := (isHomotopyKernel_kernelMor Θ hK' (kernelObj Θ hK' X)).lift
      (𝟙 (kernelObj Θ hK' X)) (Θ.congr (Category.id_comp _).symm
        (Classical.choice ((Θ.trivialObj_iff _).1 (trivialObj_kernelObj Θ hK X))))
    change lN ≫ (kernelEndofunctor Θ hK').map (kernelMor Θ hK' X) = 𝟙 (kernelObj Θ hK' X)
    refine (isHomotopyKernel_kernelMor Θ hK' X).hom_ext_congr ?_ ?_
    · dsimp only [kernelEndofunctor, lN]
      simp only [Category.assoc, IsHomotopyKernel.lift_comp, IsHomotopyKernel.lift_comp_assoc,
        Category.id_comp]
    · exact ((hOL (trivialObj_kernelObj Θ hK X) _).2).elim _ _

/-- Under strong `Θ`-kernels of identities and left orthogonality from `Θ.trivialObj`, the full
inclusion `Θ.trivialObj.ι` is `Coreflective`. -/
@[expose, instance_reducible]
noncomputable def coreflectiveTrivialObj (Θ : NullhomotopyStructure.{w} B)
    (hK : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)),
      Θ.IsStrongHomotopyKernel n (𝟙 X) ν)
    (hOL : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal A X) :
    Coreflective Θ.trivialObj.ι where
  R := Θ.trivialObj.lift (kernelEndofunctor Θ (exists_isHomotopyKernel_of_strong Θ hK))
    (trivialObj_kernelObj Θ hK)
  adj := kernelAdjunction Θ hK hOL

/-- The pre-pointed adjoint triple `Q ⊣ Θ.trivialObj.ι ⊣ N` characterizing a pre-pointed
nullhomotopy structure `Θ`. -/
@[expose] noncomputable def trivialObjAdjunctionTriple (Θ : NullhomotopyStructure.{w} B)
    (hK : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)),
      Θ.IsStrongHomotopyKernel n (𝟙 X) ν)
    (hQ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsStrongHomotopyCokernel (𝟙 X) q θ)
    (hOL : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal A X)
    (hOR : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal X A) :
    CategoryTheory.Adjunction.Triple
      (Θ.trivialObj.lift (cokernelEndofunctor Θ (exists_isHomotopyCokernel_of_strong Θ hQ))
        (trivialObj_cokernelObj Θ hQ))
      Θ.trivialObj.ι
      (Θ.trivialObj.lift (kernelEndofunctor Θ (exists_isHomotopyKernel_of_strong Θ hK))
        (trivialObj_kernelObj Θ hK)) :=
  ⟨cokernelAdjunction Θ hQ hOR, kernelAdjunction Θ hK hOL⟩

/-- For `Θ : NullhomotopyStructure.{v} B`, the preradical structure induced by
`trivialObjAdjunctionTriple` is isomorphic to `Θ`. -/
@[expose] noncomputable def ofPreradicalTrivialObjIso (Θ : NullhomotopyStructure.{v} B)
    (hK : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)),
      Θ.IsStrongHomotopyKernel n (𝟙 X) ν)
    (hQ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsStrongHomotopyCokernel (𝟙 X) q θ)
    (hOL : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal A X)
    (hOR : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal X A) :
    ofPreradical (trivialObjAdjunctionTriple Θ hK hQ hOL hOR).adj₂.counit ≅ Θ :=
  ofPreradicalKernelIso Θ (exists_isHomotopyKernel_of_strong Θ hK)

/-- For `Θ : NullhomotopyStructure.{v} B`, the precoradical structure induced by
`trivialObjAdjunctionTriple` is isomorphic to `Θ`. -/
@[expose] noncomputable def ofPrecoradicalTrivialObjIso (Θ : NullhomotopyStructure.{v} B)
    (hK : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)),
      Θ.IsStrongHomotopyKernel n (𝟙 X) ν)
    (hQ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsStrongHomotopyCokernel (𝟙 X) q θ)
    (hOL : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal A X)
    (hOR : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal X A) :
    ofPrecoradical (trivialObjAdjunctionTriple Θ hK hQ hOL hOR).adj₁.unit ≅ Θ :=
  ofPrecoradicalCokernelIso Θ (exists_isHomotopyCokernel_of_strong Θ hQ)

/-- For `Θ : NullhomotopyStructure.{v} B`, the bipreradical structure induced by
`trivialObjAdjunctionTriple` is isomorphic to `Θ`. -/
@[expose] noncomputable def ofBipreradicalTrivialObjIso (Θ : NullhomotopyStructure.{v} B)
    (hK : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)),
      Θ.IsStrongHomotopyKernel n (𝟙 X) ν)
    (hQ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsStrongHomotopyCokernel (𝟙 X) q θ)
    (hOL : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal A X)
    (hOR : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal X A) :
    ofBipreradical (trivialObjAdjunctionTriple Θ hK hQ hOL hOR).adj₁.unit
      (trivialObjAdjunctionTriple Θ hK hQ hOL hOR).adj₂.counit ≅ Θ :=
  Adjunction.Triple.bipreradicalIsoPreradical (trivialObjAdjunctionTriple Θ hK hQ hOL hOR) ≪≫
    ofPreradicalTrivialObjIso Θ hK hQ hOL hOR

/-- Universe-general version of `ofPreradicalTrivialObjIso`. -/
@[expose] noncomputable def ofPreradicalTrivialObjUliftIso (Θ : NullhomotopyStructure.{w} B)
    (hK : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)),
      Θ.IsStrongHomotopyKernel n (𝟙 X) ν)
    (hQ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsStrongHomotopyCokernel (𝟙 X) q θ)
    (hOL : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal A X)
    (hOR : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal X A) :
    (ofPreradical (trivialObjAdjunctionTriple Θ hK hQ hOL hOR).adj₂.counit).ulift.{w} ≅
      Θ.ulift.{v} :=
  ofPreradicalKernelUliftIso Θ (exists_isHomotopyKernel_of_strong Θ hK)

/-- Universe-general version of `ofPrecoradicalTrivialObjIso`. -/
@[expose] noncomputable def ofPrecoradicalTrivialObjUliftIso (Θ : NullhomotopyStructure.{w} B)
    (hK : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)),
      Θ.IsStrongHomotopyKernel n (𝟙 X) ν)
    (hQ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsStrongHomotopyCokernel (𝟙 X) q θ)
    (hOL : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal A X)
    (hOR : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal X A) :
    (ofPrecoradical (trivialObjAdjunctionTriple Θ hK hQ hOL hOR).adj₁.unit).ulift.{w} ≅
      Θ.ulift.{v} :=
  ofPrecoradicalCokernelUliftIso Θ (exists_isHomotopyCokernel_of_strong Θ hQ)

/-- Universe-general version of `ofBipreradicalTrivialObjIso`. -/
@[expose] noncomputable def ofBipreradicalTrivialObjUliftIso (Θ : NullhomotopyStructure.{w} B)
    (hK : ∀ X : B, ∃ (N : B) (n : N ⟶ X) (ν : Θ.hom (n ≫ 𝟙 X)),
      Θ.IsStrongHomotopyKernel n (𝟙 X) ν)
    (hQ : ∀ X : B, ∃ (Q : B) (q : X ⟶ Q) (θ : Θ.hom (𝟙 X ≫ q)),
      Θ.IsStrongHomotopyCokernel (𝟙 X) q θ)
    (hOL : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal A X)
    (hOR : ∀ ⦃A X : B⦄, Θ.trivialObj A → Θ.IsOrthogonal X A) :
    (ofBipreradical (trivialObjAdjunctionTriple Θ hK hQ hOL hOR).adj₁.unit
      (trivialObjAdjunctionTriple Θ hK hQ hOL hOR).adj₂.counit).ulift.{w} ≅ Θ.ulift.{v} :=
  let t := trivialObjAdjunctionTriple Θ hK hQ hOL hOR
  let e := Adjunction.Triple.bipreradicalIsoPreradical t
  let eqv : ∀ {X Y : B} (g : X ⟶ Y),
      (ofBipreradical t.adj₁.unit t.adj₂.counit).hom g ≃
        (ofPreradical t.adj₂.counit).hom g := fun g ↦
    { toFun := e.hom.app g
      invFun := e.inv.app g
      left_inv := fun φ ↦ iso_inv_hom_app e g φ
      right_inv := fun ψ ↦ iso_hom_inv_app e g ψ }
  isoOfEquiv (fun _ _ g ↦ Equiv.ulift.trans ((eqv g).trans Equiv.ulift.symm))
    (fun _ _ _ _ _ f φ h ↦ ULift.ext (e.hom.map_whisker f φ.down h)) ≪≫
    ofPreradicalTrivialObjUliftIso Θ hK hQ hOL hOR
end PrepointedCharacterization
end NullhomotopyStructure

/-! ## Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for the pre-pointed characterization:
`CategoryTheory.Arrow Type` equipped with `Arrow.nullhomotopyStructure Type` satisfies all
hypotheses of `trivialObjAdjunctionTriple`, and exhibits both nontrivial trivial and non-trivial
objects. -/
theorem exists_prepointed_char_arrow_type :
    Nontrivial (CategoryTheory.Arrow Type) ∧
      (∀ x : CategoryTheory.Arrow Type, ∃ (N : CategoryTheory.Arrow Type) (n : N ⟶ x)
          (ν : (Arrow.nullhomotopyStructure Type).hom (n ≫ 𝟙 x)),
        (Arrow.nullhomotopyStructure Type).IsStrongHomotopyKernel n (𝟙 x) ν) ∧
      (∀ x : CategoryTheory.Arrow Type, ∃ (Q : CategoryTheory.Arrow Type) (q : x ⟶ Q)
          (θ : (Arrow.nullhomotopyStructure Type).hom (𝟙 x ≫ q)),
        (Arrow.nullhomotopyStructure Type).IsStrongHomotopyCokernel (𝟙 x) q θ) ∧
      (∀ ⦃a x : CategoryTheory.Arrow Type⦄, (Arrow.nullhomotopyStructure Type).trivialObj a →
        (Arrow.nullhomotopyStructure Type).IsOrthogonal a x ∧
          (Arrow.nullhomotopyStructure Type).IsOrthogonal x a) ∧
      (∃ a b : CategoryTheory.Arrow Type, Nontrivial a.left ∧ Nontrivial b.left ∧
        (Arrow.nullhomotopyStructure Type).trivialObj a ∧
        ¬ (Arrow.nullhomotopyStructure Type).trivialObj b) := by
  let a : CategoryTheory.Arrow Type := CategoryTheory.Arrow.mk (TypeCat.ofHom (id : Bool → Bool))
  let b : CategoryTheory.Arrow Type :=
    CategoryTheory.Arrow.mk (TypeCat.ofHom (fun _ : Bool ↦ PUnit.unit))
  refine ⟨⟨⟨a, b, ?_⟩⟩, fun x ↦ ?_, fun x ↦ ?_, fun a' x ha' ↦
    Arrow.isOrthogonal_of_isIso (Arrow.trivialObj_nullhomotopyStructure_iff.1 ha') x,
    ⟨a, b, inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool),
      Arrow.trivialObj_nullhomotopyStructure_iff.2 (inferInstance : IsIso (𝟙 Bool)), fun hb ↦ ?_⟩⟩
  · intro h
    have heq : Bool = PUnit := congrArg CategoryTheory.Arrow.right h
    have hsub : Subsingleton Bool := heq ▸ inferInstanceAs (Subsingleton PUnit)
    exact Bool.false_ne_true (hsub.elim false true)
  · have : ∀ Z : CategoryTheory.Arrow Type,
        IsIso ((Arrow.idLeftFuncAdj Type).toComonad.δ.app Z) :=
      fun _ ↦ by dsimp [CategoryTheory.Adjunction.toComonad]; infer_instance
    have : IsIso (Arrow.idLeftFuncAdj Type).toComonad.δ := NatIso.isIso_of_isIso_app _
    have hs := NullhomotopyStructure.isStrongHomotopyKernel_comonad_id
      (Arrow.idLeftFuncAdj Type).toComonad x
    exact ⟨_, _, _, hs.of_iso (Arrow.nullhomotopyStructureIsoPreradical Type).symm⟩
  · have : ∀ Z : CategoryTheory.Arrow Type,
        IsIso ((Arrow.rightFuncIdAdj Type).toMonad.μ.app Z) :=
      fun _ ↦ by dsimp [CategoryTheory.Adjunction.toMonad]; infer_instance
    have : IsIso (Arrow.rightFuncIdAdj Type).toMonad.μ := NatIso.isIso_of_isIso_app _
    have hs := NullhomotopyStructure.isStrongHomotopyCokernel_monad_id
      (Arrow.rightFuncIdAdj Type).toMonad x
    exact ⟨_, _, _, hs.of_iso (Arrow.nullhomotopyStructureIsoPrecoradical Type).symm⟩
  · have := Arrow.trivialObj_nullhomotopyStructure_iff.1 hb
    have hinv : ∀ u : Bool, inv b.hom (b.hom u) = u := fun u ↦
      congrArg (fun k : Bool ⟶ Bool ↦ k u) (IsIso.hom_inv_id b.hom)
    exact Bool.false_ne_true ((hinv false).symm.trans (hinv true))

/-- Sharpness of the monad hypothesis in `associatedIdeal_ofPrecoradical_monad`: on the
nontrivial preorder category `Fin 3`, there exists a pre-coradical `γ : 𝟭 (Fin 3) ⟶ S` whose
associated ideal `(ofPrecoradical γ).associatedIdeal` is not closed. -/
theorem exists_precoradical_not_isClosedIdeal_fin_three :
    Nontrivial (Fin 3) ∧
      ∃ (S : Fin 3 ⥤ Fin 3) (γ : 𝟭 (Fin 3) ⟶ S),
        ¬ MorphismProperty.IsClosedIdeal
          (NullhomotopyStructure.ofPrecoradical γ).associatedIdeal := by
  let fObj : Fin 3 → Fin 3
    | 0 => 1
    | 1 => 2
    | 2 => 2
  have hfMono : Monotone fObj := by decide
  let S : Fin 3 ⥤ Fin 3 := hfMono.functor
  let γ : 𝟭 (Fin 3) ⟶ S :=
    { app := fun i ↦ homOfLE (match i with
        | 0 => show (0 : Fin 3) ≤ 1 from by decide
        | 1 => show (1 : Fin 3) ≤ 2 from by decide
        | 2 => show (2 : Fin 3) ≤ 2 from by decide)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  refine ⟨inferInstance, S, γ, fun hC ↦ ?_⟩
  have hg : (NullhomotopyStructure.ofPrecoradical γ).associatedIdeal
      (homOfLE (by decide : (0 : Fin 3) ≤ 1)) :=
    ⟨⟨𝟙 (1 : Fin 3), Subsingleton.elim _ _⟩⟩
  obtain ⟨Q, hQ, _, p, _⟩ :=
    (CategoryTheory.ObjectProperty.factorsThrough_iff _ _).1 (hC.le_idealOf_trivialObj _ hg)
  obtain ⟨φ⟩ := (NullhomotopyStructure.trivialObj_iff _ _).1 hQ
  have hle₁ : Q ≤ 1 := leOfHom p
  have hle₂ : fObj Q ≤ Q := leOfHom φ.1
  match Q with
  | 0 => exact absurd hle₂ (by decide)
  | 1 => exact absurd hle₂ (by decide)
  | 2 => exact absurd hle₁ (by decide)

/-- Sharpness of the `[U.Full]` hypothesis in `trivialObj_ofPrecoradical_adj` and
`isOrthogonal_of_trivialObj_ofPrecoradical_adj`: on `Type`, the faithful adjunction
`(Bool × _) ⊣ (Bool → _)` has `Bool` `(ofPrecoradical adj.unit)`-trivial, yet `Bool` is neither in
`U.essImage` nor left-orthogonal to `Bool`. -/
theorem exists_faithful_adjunction_trivialObj_not_essImage_not_isOrthogonal :
    ∃ (C U : Type ⥤ Type) (adj : C ⊣ U),
      U.Faithful ∧
      (NullhomotopyStructure.ofPrecoradical adj.unit).trivialObj Bool ∧
      ¬ U.essImage Bool ∧
      ¬ (NullhomotopyStructure.ofPrecoradical adj.unit).IsOrthogonal Bool Bool := by
  let C : Type ⥤ Type :=
    { obj X := Bool × X
      map f := TypeCat.ofHom (fun p ↦ (p.1, f p.2)) }
  let U : Type ⥤ Type :=
    { obj Y := Bool → Y
      map f := TypeCat.ofHom (fun g b ↦ f (g b)) }
  let adj : C ⊣ U := CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f := TypeCat.ofHom (fun x b ↦ f (b, x))
          invFun g := TypeCat.ofHom (fun p ↦ g p.2 p.1)
          left_inv _ := rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }
  have : U.Faithful :=
    { map_injective {X Y f g} hfg := by
        ext x
        exact congrArg (fun h : (Bool → X) ⟶ (Bool → Y) ↦ h (fun _ ↦ x) true) hfg }
  refine ⟨C, U, adj, this, ⟨⟨TypeCat.ofHom (fun f : Bool → Bool × Bool ↦ (f true).2),
    by ext b; rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨Y, ⟨e⟩⟩
    have hinj : Function.Injective e.hom := fun u v h ↦
      (congrArg (fun k : (Bool → Y) ⟶ (Bool → Y) ↦ k u) e.hom_inv_id).symm.trans <|
        (congrArg e.inv h).trans
          (congrArg (fun k : (Bool → Y) ⟶ (Bool → Y) ↦ k v) e.hom_inv_id)
    have hcard : ∀ y₁ y₂ : Y, y₁ ≠ y₂ → False := fun y₁ y₂ hne ↦ by
      let g₁ : Bool → Y := fun _ ↦ y₁
      let g₂ : Bool → Y := fun _ ↦ y₂
      let g₃ : Bool → Y := fun b ↦ cond b y₁ y₂
      have h12 : e.hom g₁ ≠ e.hom g₂ := fun h ↦ hne (congrFun (hinj h) true)
      have h13 : e.hom g₁ ≠ e.hom g₃ := fun h ↦ hne (congrFun (hinj h) false)
      have h23 : e.hom g₂ ≠ e.hom g₃ := fun h ↦ hne (congrFun (hinj h) true).symm
      cases h1 : e.hom g₁ <;> cases h2 : e.hom g₂ <;> cases h3 : e.hom g₃ <;> simp_all
    have hsub : Subsingleton Y := ⟨fun y₁ y₂ ↦ Classical.byContradiction (hcard y₁ y₂)⟩
    have hsubB : Subsingleton (Bool → Y) := inferInstance
    have h01 : e.hom (e.inv false) = e.hom (e.inv true) :=
      congrArg e.hom (hsubB.elim (e.inv false) (e.inv true))
    have hfe : e.hom (e.inv false) = false :=
      congrArg (fun k : Bool ⟶ Bool ↦ k false) e.inv_hom_id
    have hte : e.hom (e.inv true) = true :=
      congrArg (fun k : Bool ⟶ Bool ↦ k true) e.inv_hom_id
    exact Bool.false_ne_true (hfe.symm.trans (h01.trans hte))
  · intro hO
    let r₁ : (NullhomotopyStructure.ofPrecoradical adj.unit).hom (𝟙 Bool) :=
      ⟨TypeCat.ofHom (fun f : Bool → Bool × Bool ↦ (f true).2), by ext b; rfl⟩
    let r₂ : (NullhomotopyStructure.ofPrecoradical adj.unit).hom (𝟙 Bool) :=
      ⟨TypeCat.ofHom (fun f : Bool → Bool × Bool ↦ (f false).2), by ext b; rfl⟩
    have heq := congrArg (fun r ↦ r.1 (fun b ↦ (b, b))) ((hO.subsingleton (𝟙 Bool)).elim r₁ r₂)
    exact Bool.false_ne_true heq.symm
end Witnesses

end PaperLib.CategoryTheory
