module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Units
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.CategoryTheory.Quotient.Braided

/-!
# Congruence Closure, Transition Functors, and Universal Properties of Quotient Categories

This module develops the congruence closure of a morphism relation `r : HomRel C` on a category `C`,
characterizes morphism invertibility in `CategoryTheory.Quotient r`, constructs transition functors
and equivalences between quotient categories, establishes the universal functor-category equivalence
with relation-respecting functors, and develops monoidal and braided congruence closures, transition
functors, and universal monoidal quotient categories.

## Main definitions

- `PaperLib.HomRel.CongruenceClosure`: the least categorical congruence on `C` containing `r`,
  realized as the kernel relation `(CategoryTheory.Quotient.functor r).homRel`.
- `PaperLib.HomRel.MonoidalCongruenceClosure`: the least monoidal congruence on `C` containing `r`.
- `PaperLib.CategoryTheory.Quotient.Respects`: predicate that a functor `F : C ⥤ D` identifies
  `r`-related morphisms.
- `PaperLib.CategoryTheory.Quotient.map`, `PaperLib.CategoryTheory.Quotient.congrEquiv`,
  `PaperLib.CategoryTheory.Quotient.congruenceClosureEquiv`: canonical transition functors and
  strict mutual-inverse equivalences between quotient categories.
- `PaperLib.CategoryTheory.Quotient.functorCategoryEquivalence`: equivalence between
  `Quotient r ⥤ D` and the full subcategory of `C ⥤ D` spanned by functors satisfying `Respects r`.
- `PaperLib.CategoryTheory.Quotient.monoidalClosureCongrEquiv`: canonical monoidal (and braided)
  equivalence between the quotients by the monoidal closure and the monoidal congruence closure.
- `PaperLib.CategoryTheory.Quotient.intModTwoHomRel`,
  `PaperLib.CategoryTheory.Quotient.intParityHom`,
  `PaperLib.CategoryTheory.Quotient.paritySingleObjFunctor`: concrete single-object generating
  relation and parity functor on `SingleObj (Multiplicative ℤ)` and `SingleObj ℤˣ`.

## Main results

- `PaperLib.HomRel.CongruenceClosure.imp`,
  `PaperLib.HomRel.congruenceClosure_iff_eqvGen_compClosure`,
  `PaperLib.HomRel.congruenceClosure_idem`: minimality, syntactic characterization, and idempotence
  of categorical congruence closure.
- `PaperLib.CategoryTheory.Quotient.respects_congruenceClosure_iff`,
  `PaperLib.CategoryTheory.Quotient.isIso_functor_map_iff_congruenceClosure`,
  `PaperLib.CategoryTheory.Quotient.isIso_functor_map_iff`: invariance of `Respects` under
  congruence closure and invertibility of `(functor r).map f` via two-sided inverses up to
  congruence.
- `PaperLib.CategoryTheory.Quotient.existsUnique_map`,
  `PaperLib.CategoryTheory.Quotient.faithful_map_iff`,
  `PaperLib.CategoryTheory.Quotient.isEquivalence_map_iff`: existence, uniqueness, faithfulness, and
  equivalence characterizations for quotient transition functors.
- `PaperLib.HomRel.CongruenceClosure.tensorHom`,
  `PaperLib.HomRel.MonoidalCongruenceClosure.tensorHom`,
  `PaperLib.CategoryTheory.Quotient.mapMonoidal`, `PaperLib.CategoryTheory.Quotient.mapBraided`:
  stability under `tensorHom` and strong monoidal / braided structures on transition functors and
  equivalences.
- `PaperLib.CategoryTheory.Quotient.respects_monoidalClosure_iff`,
  `PaperLib.CategoryTheory.Quotient.respects_monoidalCongruenceClosure_iff`,
  `PaperLib.CategoryTheory.Quotient.existsUnique_lift_monoidalClosure`: universal monoidal
  factorization for arbitrary generating relations.
- `PaperLib.CategoryTheory.Quotient.congruenceClosure_intModTwoHomRel_iff`: exact modulo-`2`
  characterization and concrete examples on `SingleObj (Multiplicative ℤ)` and `SingleObj ℤˣ`.

## References

- Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics 5, Springer-Verlag, New York, 1998, doi:10.1007/978-1-4757-4721-8.
- Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Encyclopedia of Mathematics and its Applications 50, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511525858.
- Marek A. Bednarczyk, Andrzej M. Borzyszkowski, and Wiesław Pawłowski, "Generalized congruences —
  Epimorphisms in Cat", *Theory Appl. Categ.* 5 (1999), 266–280, doi:10.70930/tac/qvcc7jet. -/

public section

namespace PaperLib

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory

namespace HomRel

section Category

variable {C : Type*} [Category* C]

/-- Congruence closure of `r : HomRel C`, realized as `(CategoryTheory.Quotient.functor r).homRel`.
-/
@[expose]
def CongruenceClosure (r : HomRel C) : HomRel C :=
  (_root_.CategoryTheory.Quotient.functor r).homRel

/-- Definitional equality for `PaperLib.HomRel.CongruenceClosure`. -/
theorem congruenceClosure_def (r : HomRel C) :
    CongruenceClosure r = (_root_.CategoryTheory.Quotient.functor r).homRel := rfl

/-- Two parallel morphisms lie in `CongruenceClosure r` iff they have equal images in `Quotient r`.
-/
@[simp, grind =]
theorem congruenceClosure_iff_map_eq (r : HomRel C) {X Y : C} (f g : X ⟶ Y) :
    CongruenceClosure r f g ↔
      (_root_.CategoryTheory.Quotient.functor r).map f =
        (_root_.CategoryTheory.Quotient.functor r).map g := by
  rw [congruenceClosure_def, Functor.homRel_iff]

/-- Equivalence of `CongruenceClosure r` with `Relation.EqvGen` of `HomRel.CompClosure r`. -/
theorem congruenceClosure_iff_eqvGen_compClosure (r : HomRel C) {X Y : C} (f g : X ⟶ Y) :
    CongruenceClosure r f g ↔
      Relation.EqvGen (@_root_.CategoryTheory.HomRel.CompClosure C _ r X Y) f g := by
  rw [congruenceClosure_def, _root_.CategoryTheory.Quotient.functor_homRel_eq_compClosure_eqvGen]

/-- Any pair of morphisms related by `r` is related by `CongruenceClosure r`. -/
theorem CongruenceClosure.of {r : HomRel C} {X Y : C} {f g : X ⟶ Y} (h : r f g) :
    CongruenceClosure r f g :=
  (congruenceClosure_iff_map_eq r f g).mpr (_root_.CategoryTheory.Quotient.sound r h)

/-- The congruence closure of any morphism relation is a categorical congruence. -/
instance instCongruenceCongruenceClosure (r : HomRel C) : Congruence (CongruenceClosure r) :=
  Functor.congruence_homRel (_root_.CategoryTheory.Quotient.functor r)

/-- `CongruenceClosure r` is the least categorical congruence on `C` containing `r`. -/
theorem CongruenceClosure.imp {r s : HomRel C} [Congruence s]
    (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → s f g) {X Y : C} {f g : X ⟶ Y}
    (hfg : CongruenceClosure r f g) : s f g := by
  rw [← _root_.CategoryTheory.Quotient.functor_map_eq_iff s]
  let Φ := _root_.CategoryTheory.Quotient.lift r (_root_.CategoryTheory.Quotient.functor s)
    (fun _ _ _ _ hr ↦ _root_.CategoryTheory.Quotient.sound s (h hr))
  exact (_root_.CategoryTheory.Quotient.lift_map_functor_map r _ _ f).symm.trans
    ((congrArg Φ.map ((congruenceClosure_iff_map_eq r f g).mp hfg)).trans
      (_root_.CategoryTheory.Quotient.lift_map_functor_map r _ _ g))

/-- A categorical congruence coincides with its congruence closure on each hom-set. -/
theorem congruenceClosure_iff_self {r : HomRel C} [Congruence r] {X Y : C} (f g : X ⟶ Y) :
    CongruenceClosure r f g ↔ r f g :=
  (congruenceClosure_iff_map_eq r f g).trans
    (_root_.CategoryTheory.Quotient.functor_map_eq_iff r f g)

/-- A categorical congruence equals its own congruence closure. -/
@[simp]
theorem congruenceClosure_eq_self {r : HomRel C} [Congruence r] : CongruenceClosure r = r := by
  funext X Y f g; exact propext (congruenceClosure_iff_self f g)

/-- Congruence closure is idempotent. -/
theorem congruenceClosure_idem (r : HomRel C) :
    CongruenceClosure (CongruenceClosure r) = CongruenceClosure r :=
  congruenceClosure_eq_self

end Category

section Monoidal

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The congruence closure of a monoidal morphism relation is again monoidal. -/
instance isMonoidal_congruenceClosure (r : HomRel C) [r.IsMonoidal] :
    (CongruenceClosure r).IsMonoidal :=
  _root_.HomRel.isMonoidal_homRel (_root_.CategoryTheory.Quotient.functor r)

/-- For a monoidal morphism relation `r`, `CongruenceClosure r` is stable under `tensorHom`. -/
theorem CongruenceClosure.tensorHom {r : HomRel C} [r.IsMonoidal] {X₁ Y₁ X₂ Y₂ : C}
    {f₁ g₁ : X₁ ⟶ Y₁} {f₂ g₂ : X₂ ⟶ Y₂}
    (h₁ : CongruenceClosure r f₁ g₁) (h₂ : CongruenceClosure r f₂ g₂) :
    CongruenceClosure r (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) := by
  rw [congruenceClosure_iff_map_eq] at h₁ h₂ ⊢
  rw [← _root_.CategoryTheory.Quotient.map_tensorHom_map, h₁, h₂,
    _root_.CategoryTheory.Quotient.map_tensorHom_map]

/-- Least monoidal congruence containing `r`, defined as `CongruenceClosure (MonoidalClosure r)`. -/
@[expose]
def MonoidalCongruenceClosure (r : HomRel C) : HomRel C :=
  CongruenceClosure (_root_.HomRel.MonoidalClosure r)

/-- Definitional equality for `PaperLib.HomRel.MonoidalCongruenceClosure`. -/
theorem monoidalCongruenceClosure_def (r : HomRel C) :
    MonoidalCongruenceClosure r = CongruenceClosure (_root_.HomRel.MonoidalClosure r) := rfl

/-- Two parallel morphisms lie in `MonoidalCongruenceClosure r` iff they have equal images in
`Quotient (MonoidalClosure r)`. -/
@[simp, grind =]
theorem monoidalCongruenceClosure_iff_map_eq (r : HomRel C) {X Y : C} (f g : X ⟶ Y) :
    MonoidalCongruenceClosure r f g ↔
      (_root_.CategoryTheory.Quotient.functor (_root_.HomRel.MonoidalClosure r)).map f =
        (_root_.CategoryTheory.Quotient.functor (_root_.HomRel.MonoidalClosure r)).map g := by
  rw [monoidalCongruenceClosure_def, congruenceClosure_iff_map_eq]

/-- Any pair of morphisms related by `r` lies in `MonoidalCongruenceClosure r`. -/
theorem MonoidalCongruenceClosure.of {r : HomRel C} {X Y : C} {f g : X ⟶ Y} (h : r f g) :
    MonoidalCongruenceClosure r f g :=
  CongruenceClosure.of (_root_.HomRel.MonoidalClosure.of h)

/-- `MonoidalCongruenceClosure r` is a categorical congruence on `C`. -/
instance instCongruenceMonoidalCongruenceClosure (r : HomRel C) :
    Congruence (MonoidalCongruenceClosure r) :=
  inferInstanceAs (Congruence (CongruenceClosure (_root_.HomRel.MonoidalClosure r)))

/-- `MonoidalCongruenceClosure r` is stable under left and right whiskering. -/
instance isMonoidal_monoidalCongruenceClosure (r : HomRel C) :
    (MonoidalCongruenceClosure r).IsMonoidal :=
  inferInstanceAs (CongruenceClosure (_root_.HomRel.MonoidalClosure r)).IsMonoidal

/-- `MonoidalCongruenceClosure r` is stable under the tensor product of morphisms. -/
theorem MonoidalCongruenceClosure.tensorHom {r : HomRel C} {X₁ Y₁ X₂ Y₂ : C}
    {f₁ g₁ : X₁ ⟶ Y₁} {f₂ g₂ : X₂ ⟶ Y₂}
    (h₁ : MonoidalCongruenceClosure r f₁ g₁) (h₂ : MonoidalCongruenceClosure r f₂ g₂) :
    MonoidalCongruenceClosure r (f₁ ⊗ₘ f₂) (g₁ ⊗ₘ g₂) :=
  CongruenceClosure.tensorHom h₁ h₂

/-- `MonoidalCongruenceClosure r` is the least monoidal congruence on `C` containing `r`. -/
theorem MonoidalCongruenceClosure.imp {r s : HomRel C} [Congruence s] [s.IsMonoidal]
    (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → s f g) {X Y : C} {f g : X ⟶ Y}
    (hfg : MonoidalCongruenceClosure r f g) : s f g :=
  CongruenceClosure.imp (r := _root_.HomRel.MonoidalClosure r)
    (fun ⦃_ _⦄ ⦃_ _⦄ hm ↦ _root_.HomRel.MonoidalClosure.imp h hm) hfg

/-- A monoidal congruence coincides with its monoidal congruence closure on each hom-set. -/
theorem monoidalCongruenceClosure_iff_self {r : HomRel C} [Congruence r] [r.IsMonoidal]
    {X Y : C} (f g : X ⟶ Y) : MonoidalCongruenceClosure r f g ↔ r f g :=
  ⟨MonoidalCongruenceClosure.imp (fun _ _ _ _ hr ↦ hr), MonoidalCongruenceClosure.of⟩

/-- A monoidal congruence equals its own monoidal congruence closure. -/
@[simp]
theorem monoidalCongruenceClosure_eq_self {r : HomRel C} [Congruence r] [r.IsMonoidal] :
    MonoidalCongruenceClosure r = r := by
  funext X Y f g; exact propext (monoidalCongruenceClosure_iff_self f g)

/-- Monoidal congruence closure is idempotent. -/
theorem monoidalCongruenceClosure_idem (r : HomRel C) :
    MonoidalCongruenceClosure (MonoidalCongruenceClosure r) = MonoidalCongruenceClosure r :=
  monoidalCongruenceClosure_eq_self

end Monoidal

end HomRel

namespace CategoryTheory.Quotient

open _root_.CategoryTheory.Quotient

section Respects

variable {C : Type*} [Category* C]

/-- A functor `F : C ⥤ D` respects `r : HomRel C` when it maps `r`-related morphisms to equal
morphisms in `D`. -/
@[expose]
def Respects {D : Type*} [Category* D] (r : HomRel C) (F : C ⥤ D) : Prop :=
  ∀ ⦃X Y : C⦄ (f₁ f₂ : X ⟶ Y), r f₁ f₂ → F.map f₁ = F.map f₂

/-- Definitional equality for `PaperLib.CategoryTheory.Quotient.Respects`. -/
theorem respects_def {D : Type*} [Category* D] (r : HomRel C) (F : C ⥤ D) :
    Respects r F = ∀ ⦃X Y : C⦄ (f₁ f₂ : X ⟶ Y), r f₁ f₂ → F.map f₁ = F.map f₂ := rfl

/-- Defining equivalence for `PaperLib.CategoryTheory.Quotient.Respects`. -/
theorem respects_iff {D : Type*} [Category* D] (r : HomRel C) (F : C ⥤ D) :
    Respects r F ↔ ∀ ⦃X Y : C⦄ (f₁ f₂ : X ⟶ Y), r f₁ f₂ → F.map f₁ = F.map f₂ := Iff.rfl

/-- The canonical quotient functor `functor r : C ⥤ Quotient r` respects `r`. -/
theorem respects_functor (r : HomRel C) : Respects r (functor r) :=
  fun _ _ _ _ h ↦ _root_.CategoryTheory.Quotient.sound r h

/-- Postcomposing an `r`-respecting functor with any functor preserves `Respects r`. -/
theorem Respects.comp {D E : Type*} [Category* D] [Category* E] {r : HomRel C} {F : C ⥤ D}
    (hF : Respects r F) (G : D ⥤ E) : Respects r (F ⋙ G) :=
  fun _ _ f₁ f₂ hr ↦ by simp only [Functor.comp_map]; exact congrArg G.map (hF f₁ f₂ hr)

/-- A functor respects `PaperLib.HomRel.CongruenceClosure r` if and only if it respects `r`. -/
@[simp, grind =]
theorem respects_congruenceClosure_iff {D : Type*} [Category* D] (r : HomRel C) (F : C ⥤ D) :
    Respects (HomRel.CongruenceClosure r) F ↔ Respects r F :=
  ⟨fun h _ _ f₁ f₂ hr ↦ h f₁ f₂ (HomRel.CongruenceClosure.of hr),
    fun h _ _ _ _ hfg ↦ HomRel.CongruenceClosure.imp (s := F.homRel) (fun _ _ u v ↦ h u v) hfg⟩

/-- `(functor r).map f` is an isomorphism in `Quotient r` iff `f` admits a two-sided inverse up to
`PaperLib.HomRel.CongruenceClosure r`. -/
theorem isIso_functor_map_iff_congruenceClosure (r : HomRel C) {X Y : C} (f : X ⟶ Y) :
    IsIso ((functor r).map f) ↔
      ∃ g : Y ⟶ X, HomRel.CongruenceClosure r (f ≫ g) (𝟙 X) ∧
        HomRel.CongruenceClosure r (g ≫ f) (𝟙 Y) := by
  constructor
  · intro _
    obtain ⟨g, hg⟩ := (functor r).map_surjective (inv ((functor r).map f))
    exact ⟨g,
      (HomRel.congruenceClosure_iff_map_eq r _ _).mpr
        (by rw [Functor.map_comp, hg, IsIso.hom_inv_id, _root_.CategoryTheory.Functor.map_id]),
      (HomRel.congruenceClosure_iff_map_eq r _ _).mpr
        (by rw [Functor.map_comp, hg, IsIso.inv_hom_id, _root_.CategoryTheory.Functor.map_id])⟩
  · rintro ⟨g, hfg, hgf⟩
    exact ⟨⟨(functor r).map g,
      by rw [← Functor.map_comp, (HomRel.congruenceClosure_iff_map_eq r _ _).mp hfg,
        _root_.CategoryTheory.Functor.map_id],
      by rw [← Functor.map_comp, (HomRel.congruenceClosure_iff_map_eq r _ _).mp hgf,
        _root_.CategoryTheory.Functor.map_id]⟩⟩

/-- When `r` is a congruence, `(functor r).map f` is an isomorphism in `Quotient r` iff `f` admits a
two-sided inverse up to `r`. -/
theorem isIso_functor_map_iff (r : HomRel C) [Congruence r] {X Y : C} (f : X ⟶ Y) :
    IsIso ((functor r).map f) ↔ ∃ g : Y ⟶ X, r (f ≫ g) (𝟙 X) ∧ r (g ≫ f) (𝟙 Y) := by
  simp_rw [isIso_functor_map_iff_congruenceClosure, HomRel.congruenceClosure_iff_self]

end Respects

section Transition

variable {C : Type*} [Category* C]

/-- Transition functor `Quotient r ⥤ Quotient s` induced by
`r ⊆ PaperLib.HomRel.CongruenceClosure s`. -/
@[expose, implicit_reducible]
def map {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g) :
    Quotient r ⥤ Quotient s :=
  lift r (functor s) (fun _ _ _ _ hr ↦ (HomRel.congruenceClosure_iff_map_eq s _ _).mp (h hr))

/-- Definitional equality for `PaperLib.CategoryTheory.Quotient.map`. -/
theorem map_def {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g) :
    map h = lift r (functor s)
      (fun _ _ _ _ hr ↦ (HomRel.congruenceClosure_iff_map_eq s _ _).mp (h hr)) :=
  Eq.refl (map h)

/-- Precomposing the transition functor `map h` with `functor r` recovers `functor s`. -/
theorem functor_comp_map {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g) :
    functor r ⋙ map h = functor s :=
  lift_spec r (functor s) _

/-- Any functor `Φ : Quotient r ⥤ Quotient s` satisfying `functor r ⋙ Φ = functor s` equals
`map h`. -/
theorem map_unique {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g)
    (Φ : Quotient r ⥤ Quotient s) (hΦ : functor r ⋙ Φ = functor s) : Φ = map h :=
  lift_unique r (functor s) _ Φ hΦ

/-- Existence and uniqueness of the transition functor `Quotient r ⥤ Quotient s` commuting with the
canonical quotient functors. -/
theorem existsUnique_map {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g) :
    ∃! Φ : Quotient r ⥤ Quotient s, functor r ⋙ Φ = functor s :=
  ⟨map h, functor_comp_map h, map_unique h⟩

/-- Action of `map h` on `(functor r).obj X`. -/
@[simp, grind =]
theorem map_obj {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g) (X : C) :
    (map h).obj ((functor r).obj X) = (functor s).obj X :=
  lift_obj_functor_obj r (functor s) _ X

/-- Action of `map h` on `(functor r).map f`. -/
@[simp, grind =]
theorem map_map {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g)
    {X Y : C} (f : X ⟶ Y) :
    (map h).map ((functor r).map f) = (functor s).map f :=
  lift_map_functor_map r (functor s) _ f

/-- Every transition functor `map h : Quotient r ⥤ Quotient s` is full. -/
instance full_map {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g) : (map h).Full where
  map_surjective {U V} u := by
    obtain ⟨U⟩ := U; obtain ⟨V⟩ := V
    obtain ⟨f, rfl⟩ := (functor s).map_surjective u
    exact ⟨(functor r).map f, map_map h f⟩

/-- Every transition functor `map h : Quotient r ⥤ Quotient s` is essentially surjective. -/
instance essSurj_map {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g) : (map h).EssSurj where
  mem_essImage := fun ⟨X⟩ ↦ ⟨(functor r).obj X, ⟨eqToIso (map_obj h X)⟩⟩

/-- `map h : Quotient r ⥤ Quotient s` is faithful iff `CongruenceClosure s ⊆ CongruenceClosure r`.
-/
theorem faithful_map_iff_imp {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g) :
    (map h).Faithful ↔
      ∀ ⦃X Y : C⦄ (f g : X ⟶ Y),
        HomRel.CongruenceClosure s f g → HomRel.CongruenceClosure r f g := by
  constructor
  · intro _ X Y f g hs
    rw [HomRel.congruenceClosure_iff_map_eq] at hs ⊢
    exact (map h).map_injective (by rw [map_map, map_map, hs])
  · intro hinv
    refine ⟨fun {U V} u₁ u₂ hu ↦ ?_⟩
    obtain ⟨U⟩ := U; obtain ⟨V⟩ := V
    obtain ⟨f, rfl⟩ := (functor r).map_surjective u₁
    obtain ⟨g, rfl⟩ := (functor r).map_surjective u₂
    rw [map_map, map_map, ← HomRel.congruenceClosure_iff_map_eq] at hu
    exact (HomRel.congruenceClosure_iff_map_eq r f g).mp (hinv f g hu)

/-- `map h : Quotient r ⥤ Quotient s` is faithful iff `CongruenceClosure r = CongruenceClosure s`.
-/
theorem faithful_map_iff {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g) :
    (map h).Faithful ↔ HomRel.CongruenceClosure r = HomRel.CongruenceClosure s := by
  rw [faithful_map_iff_imp]
  exact ⟨fun hinv ↦ by funext X Y f g; exact propext ⟨HomRel.CongruenceClosure.imp h, hinv f g⟩,
    fun heq _ _ _ _ hs ↦ heq ▸ hs⟩

/-- `map h : Quotient r ⥤ Quotient s` is an equivalence of categories iff `r` and `s` have equal
congruence closures. -/
theorem isEquivalence_map_iff {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g) :
    (map h).IsEquivalence ↔ HomRel.CongruenceClosure r = HomRel.CongruenceClosure s := by
  rw [← faithful_map_iff h]
  exact ⟨fun hEqv ↦ hEqv.faithful, fun _ ↦ {}⟩

/-- The self-transition functor on `Quotient r` is the identity functor. -/
@[simp]
theorem map_id (r : HomRel C) :
    map (r := r) (s := r) (fun _ _ _ _ hr ↦ HomRel.CongruenceClosure.of hr) = 𝟭 (Quotient r) :=
  (lift_unique r (functor r) _ (𝟭 (Quotient r)) (Functor.comp_id (functor r))).symm

/-- Transition functors between quotient categories compose to a transition functor. -/
theorem map_comp {r s t : HomRel C}
    (h₁ : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g)
    (h₂ : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, s f g → HomRel.CongruenceClosure t f g) :
    map h₁ ⋙ map h₂ = map (fun _ _ _ _ hr ↦ HomRel.CongruenceClosure.imp h₂ (h₁ hr)) :=
  lift_unique r (functor t) _ _ (by rw [← Functor.assoc, functor_comp_map, functor_comp_map])

/-- Explicit equivalence `Quotient r ≌ Quotient s` induced by equivalence of congruence closures. -/
@[expose]
def congrEquiv {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y),
      HomRel.CongruenceClosure r f g ↔ HomRel.CongruenceClosure s f g) :
    Quotient r ≌ Quotient s where
  functor := map (fun _ _ f g hr ↦ (h f g).mp (HomRel.CongruenceClosure.of hr))
  inverse := map (fun _ _ f g hs ↦ (h f g).mpr (HomRel.CongruenceClosure.of hs))
  unitIso := natIsoLift r (Iso.refl (functor r))
  counitIso := natIsoLift s (Iso.refl (functor s))
  functor_unitIso_comp U := by
    obtain ⟨X, rfl⟩ : ∃ X, (functor r).obj X = U := ⟨U.as, rfl⟩
    rw [natIsoLift_hom, natIsoLift_hom, natTransLift_app]
    change (map _).map (𝟙 ((functor r).obj X)) ≫ _ = _
    rw [_root_.CategoryTheory.Functor.map_id, Category.id_comp]; rfl

/-- The forward functor of `congrEquiv h` is the transition functor `Quotient r ⥤ Quotient s`. -/
theorem congrEquiv_functor {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y),
      HomRel.CongruenceClosure r f g ↔ HomRel.CongruenceClosure s f g) :
    (congrEquiv h).functor =
      map (fun _ _ f g hr ↦ (h f g).mp (HomRel.CongruenceClosure.of hr)) :=
  Eq.refl (congrEquiv h).functor

/-- The inverse functor of `congrEquiv h` is the transition functor `Quotient s ⥤ Quotient r`. -/
theorem congrEquiv_inverse {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y),
      HomRel.CongruenceClosure r f g ↔ HomRel.CongruenceClosure s f g) :
    (congrEquiv h).inverse =
      map (fun _ _ f g hs ↦ (h f g).mpr (HomRel.CongruenceClosure.of hs)) :=
  Eq.refl (congrEquiv h).inverse

/-- `(congrEquiv h).functor` and `(congrEquiv h).inverse` compose strictly to `𝟭 (Quotient r)`. -/
@[simp]
theorem congrEquiv_functor_comp_inverse {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y),
      HomRel.CongruenceClosure r f g ↔ HomRel.CongruenceClosure s f g) :
    (congrEquiv h).functor ⋙ (congrEquiv h).inverse = 𝟭 (Quotient r) := by
  rw [congrEquiv_functor, congrEquiv_inverse, map_comp, map_id]

/-- `(congrEquiv h).inverse` and `(congrEquiv h).functor` compose strictly to `𝟭 (Quotient s)`. -/
@[simp]
theorem congrEquiv_inverse_comp_functor {r s : HomRel C}
    (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y),
      HomRel.CongruenceClosure r f g ↔ HomRel.CongruenceClosure s f g) :
    (congrEquiv h).inverse ⋙ (congrEquiv h).functor = 𝟭 (Quotient s) := by
  rw [congrEquiv_inverse, congrEquiv_functor, map_comp, map_id]

/-- Canonical equivalence between `Quotient r` and
`Quotient (PaperLib.HomRel.CongruenceClosure r)`. -/
@[expose]
def congruenceClosureEquiv (r : HomRel C) :
    Quotient r ≌ Quotient (HomRel.CongruenceClosure r) :=
  congrEquiv fun _ _ f g ↦ (HomRel.congruenceClosure_iff_self f g).symm

/-- Definitional equality for `PaperLib.CategoryTheory.Quotient.congruenceClosureEquiv`. -/
theorem congruenceClosureEquiv_def (r : HomRel C) :
    congruenceClosureEquiv r =
      congrEquiv (r := r) (s := HomRel.CongruenceClosure r)
        (fun _ _ f g ↦ (HomRel.congruenceClosure_iff_self f g).symm) := rfl

/-- Forward transition functor of `congruenceClosureEquiv r`. -/
theorem congruenceClosureEquiv_functor (r : HomRel C) :
    (congruenceClosureEquiv r).functor =
      map (r := r) (s := HomRel.CongruenceClosure r) (fun _ _ f g hr ↦
        (HomRel.congruenceClosure_iff_self f g).mpr (HomRel.CongruenceClosure.of hr)) := rfl

/-- Inverse transition functor of `congruenceClosureEquiv r`. -/
theorem congruenceClosureEquiv_inverse (r : HomRel C) :
    (congruenceClosureEquiv r).inverse =
      map (r := HomRel.CongruenceClosure r) (s := r) (fun _ _ f g hs ↦
        (HomRel.congruenceClosure_iff_self f g).mp (HomRel.CongruenceClosure.of hs)) := rfl

/-- Precomposing `(congruenceClosureEquiv r).functor` with `functor r` yields
`functor (PaperLib.HomRel.CongruenceClosure r)`. -/
theorem functor_comp_congruenceClosureEquiv_functor (r : HomRel C) :
    functor r ⋙ (congruenceClosureEquiv r).functor =
      functor (HomRel.CongruenceClosure r) := by
  rw [congruenceClosureEquiv_functor]; exact functor_comp_map _

/-- `(congruenceClosureEquiv r).functor` and `.inverse` compose strictly to `𝟭 (Quotient r)`. -/
@[simp]
theorem congruenceClosureEquiv_functor_comp_inverse (r : HomRel C) :
    (congruenceClosureEquiv r).functor ⋙ (congruenceClosureEquiv r).inverse = 𝟭 (Quotient r) :=
  congrEquiv_functor_comp_inverse _

/-- `(congruenceClosureEquiv r).inverse` and `.functor` compose strictly to `𝟭 _`. -/
@[simp]
theorem congruenceClosureEquiv_inverse_comp_functor (r : HomRel C) :
    (congruenceClosureEquiv r).inverse ⋙ (congruenceClosureEquiv r).functor =
      𝟭 (Quotient (HomRel.CongruenceClosure r)) :=
  congrEquiv_inverse_comp_functor _

/-- Universal equivalence between `Quotient r ⥤ D` and the full subcategory of `C ⥤ D` spanned by
functors satisfying `Respects r`. -/
@[expose]
def functorCategoryEquivalence (r : HomRel C) (D : Type*) [Category* D] :
    (Quotient r ⥤ D) ≌ ObjectProperty.FullSubcategory (Respects r : ObjectProperty (C ⥤ D)) where
  functor :=
    { obj := fun G ↦ ⟨functor r ⋙ G, (respects_functor r).comp G⟩
      map := fun τ ↦ ObjectProperty.homMk (Functor.whiskerLeft (functor r) τ)
      map_id := fun _ ↦ by ext; simp
      map_comp := fun _ _ ↦ by ext; simp }
  inverse :=
    { obj := fun F ↦ lift r F.obj (fun _ _ f₁ f₂ hr ↦ F.property f₁ f₂ hr)
      map := fun {F₁ F₂} τ ↦ natTransLift r (F := lift r F₁.obj _) (G := lift r F₂.obj _) τ.hom
      map_id := fun F ↦ natTransLift_id r (lift r F.obj _)
      map_comp := fun {F₁ F₂ F₃} τ₁ τ₂ ↦
        (comp_natTransLift r (F := lift r F₁.obj _) (G := lift r F₂.obj _) (H := lift r F₃.obj _)
          τ₁.hom τ₂.hom).symm }
  unitIso :=
    NatIso.ofComponents
      (fun G ↦ natIsoLift r (F := G)
        (G := lift r (functor r ⋙ G) (fun _ _ f₁ f₂ hr ↦ (respects_functor r).comp G f₁ f₂ hr))
        (Iso.refl (functor r ⋙ G)))
      (fun _ ↦ by apply natTrans_ext; ext X; simp)
  counitIso :=
    NatIso.ofComponents (fun F ↦ Iso.refl F) (fun τ ↦ by
      apply ObjectProperty.hom_ext; ext X; dsimp
      exact (Category.comp_id (τ.hom.app X)).trans (Category.id_comp (τ.hom.app X)).symm)
  functor_unitIso_comp _ := by apply ObjectProperty.hom_ext; ext X; simp

/-- `(functorCategoryEquivalence r D).functor` precomposes `G : Quotient r ⥤ D` with `functor r`. -/
@[simp]
theorem functorCategoryEquivalence_functor_obj_obj (r : HomRel C) (D : Type*) [Category* D]
    (G : Quotient r ⥤ D) :
    ((functorCategoryEquivalence r D).functor.obj G).obj = functor r ⋙ G := rfl

/-- `(functorCategoryEquivalence r D).functor` whiskers natural transformations by `functor r`. -/
@[simp]
theorem functorCategoryEquivalence_functor_map_hom (r : HomRel C) (D : Type*) [Category* D]
    {G₁ G₂ : Quotient r ⥤ D} (τ : G₁ ⟶ G₂) :
    ((functorCategoryEquivalence r D).functor.map τ).hom = Functor.whiskerLeft (functor r) τ := rfl

/-- `(functorCategoryEquivalence r D).inverse` lifts `r`-respecting functors through `Quotient r`.
-/
@[simp]
theorem functorCategoryEquivalence_inverse_obj (r : HomRel C) (D : Type*) [Category* D]
    (F : ObjectProperty.FullSubcategory (Respects r : ObjectProperty (C ⥤ D))) :
    (functorCategoryEquivalence r D).inverse.obj F =
      lift r F.obj (fun _ _ f₁ f₂ hr ↦ F.property f₁ f₂ hr) := rfl

end Transition

section Monoidal

variable {C : Type*} [Category* C] [MonoidalCategory C]

section TransitionMonoidal

variable {r s : HomRel C} [r.IsMonoidal] [s.IsMonoidal]
  (h : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g)

/-- When `r` and `s` are monoidal relations, `map h` is strong monoidal with identity structure
morphisms. -/
instance mapMonoidal : (map h).Monoidal :=
  liftMonoidal (functor s) _

/-- The lax monoidal unit morphism of `map h` is the identity. -/
@[simp]
theorem map_ε : Functor.LaxMonoidal.ε (map h) = 𝟙 _ :=
  (lift_ε (functor s) _).trans functor_ε

/-- The oplax monoidal counit morphism of `map h` is the identity. -/
@[simp]
theorem map_η : Functor.OplaxMonoidal.η (map h) = 𝟙 _ :=
  (lift_η (functor s) _).trans functor_η

/-- The lax monoidal tensorator of `map h` on classes is the identity. -/
@[simp]
theorem map_μ (X Y : C) :
    Functor.LaxMonoidal.μ (map h) ((functor r).obj X) ((functor r).obj Y) = 𝟙 _ :=
  (lift_μ (functor s) _ X Y).trans (functor_μ X Y)

/-- The oplax monoidal inverse tensorator of `map h` on classes is the identity. -/
@[simp]
theorem map_δ (X Y : C) :
    Functor.OplaxMonoidal.δ (map h) ((functor r).obj X) ((functor r).obj Y) = 𝟙 _ :=
  (lift_δ (functor s) _ X Y).trans (functor_δ X Y)

/-- Over a braided monoidal category, the quotient transition functor `map h` is braided. -/
noncomputable instance mapBraided [BraidedCategory C] : (map h).Braided :=
  liftBraided r (functor s) _

end TransitionMonoidal

section CongrEquivMonoidal

variable {r s : HomRel C} [r.IsMonoidal] [s.IsMonoidal]
  (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y),
    HomRel.CongruenceClosure r f g ↔ HomRel.CongruenceClosure s f g)

/-- Strong monoidal structure on `(congrEquiv h).functor` for monoidal relations `r` and `s`. -/
instance congrEquivFunctorMonoidal : (congrEquiv h).functor.Monoidal :=
  mapMonoidal (fun _ _ f g hr ↦ (h f g).mp (HomRel.CongruenceClosure.of hr))

/-- Strong monoidal structure on `(congrEquiv h).inverse` for monoidal relations `r` and `s`. -/
instance congrEquivInverseMonoidal : (congrEquiv h).inverse.Monoidal :=
  mapMonoidal (fun _ _ f g hs ↦ (h f g).mpr (HomRel.CongruenceClosure.of hs))

/-- When `r` and `s` are monoidal relations with the same congruence closure, `congrEquiv h` is a
monoidal equivalence of categories. -/
instance isMonoidal_congrEquiv : (congrEquiv h).IsMonoidal where
  leftAdjoint_ε := by
    let h₁ : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g :=
      fun _ _ f g hr ↦ (h f g).mp (HomRel.CongruenceClosure.of hr)
    let h₂ : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, s f g → HomRel.CongruenceClosure r f g :=
      fun _ _ f g hs ↦ (h f g).mpr (HomRel.CongruenceClosure.of hs)
    change Functor.LaxMonoidal.ε (map h₂) =
      𝟙 ((functor r).obj (𝟙_ C)) ≫ (map h₂).map (Functor.OplaxMonoidal.η (map h₁))
    rw [map_ε, map_η]
    have hid :
        (map h₂).map (𝟙 ((map h₁).obj (𝟙_ (Quotient r)))) = 𝟙 ((functor r).obj (𝟙_ C)) :=
      (map h₂).map_id ((functor s).obj (𝟙_ C))
    rw [hid, Category.id_comp]; rfl
  leftAdjoint_μ U V := by
    obtain ⟨X⟩ := U; obtain ⟨Y⟩ := V
    let h₁ : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, r f g → HomRel.CongruenceClosure s f g :=
      fun _ _ f g hr ↦ (h f g).mp (HomRel.CongruenceClosure.of hr)
    let h₂ : ∀ ⦃X Y : C⦄ ⦃f g : X ⟶ Y⦄, s f g → HomRel.CongruenceClosure r f g :=
      fun _ _ f g hs ↦ (h f g).mpr (HomRel.CongruenceClosure.of hs)
    change Functor.LaxMonoidal.μ (map h₂) ((functor s).obj X) ((functor s).obj Y) =
      𝟙 ((functor r).obj (X ⊗ Y)) ≫
        (map h₂).map (Functor.OplaxMonoidal.δ (map h₁) ((functor r).obj X) ((functor r).obj Y) ≫
          (𝟙 ((functor s).obj X) ⊗ₘ 𝟙 ((functor s).obj Y)))
    rw [map_μ, map_δ]
    have htensor :
        (𝟙 ((functor s).obj X) : (functor s).obj X ⟶ (functor s).obj X) ⊗ₘ
          (𝟙 ((functor s).obj Y) : (functor s).obj Y ⟶ (functor s).obj Y) =
          𝟙 ((functor s).obj (X ⊗ Y)) :=
      MonoidalCategory.id_tensorHom_id ((functor s).obj X) ((functor s).obj Y)
    have hcomp :
        𝟙 ((map h₁).obj ((functor r).obj X ⊗ (functor r).obj Y)) ≫
          𝟙 ((functor s).obj (X ⊗ Y)) = 𝟙 ((functor s).obj (X ⊗ Y)) :=
      Category.id_comp (𝟙 ((functor s).obj (X ⊗ Y)))
    rw [htensor, hcomp, (map h₂).map_id ((functor s).obj (X ⊗ Y)), Category.id_comp]; rfl

/-- Braided monoidal structure on `(congrEquiv h).functor` over a braided monoidal category. -/
noncomputable instance congrEquivFunctorBraided [BraidedCategory C] :
    (congrEquiv h).functor.Braided :=
  mapBraided (fun _ _ f g hr ↦ (h f g).mp (HomRel.CongruenceClosure.of hr))

/-- Braided monoidal structure on `(congrEquiv h).inverse` over a braided monoidal category. -/
noncomputable instance congrEquivInverseBraided [BraidedCategory C] :
    (congrEquiv h).inverse.Braided :=
  mapBraided (fun _ _ f g hs ↦ (h f g).mpr (HomRel.CongruenceClosure.of hs))

end CongrEquivMonoidal

section MonoidalUniversal

/-- Canonical equivalence `Quotient (HomRel.MonoidalClosure r) ≌
Quotient (PaperLib.HomRel.MonoidalCongruenceClosure r)` for an arbitrary relation `r` on a monoidal
category. -/
@[expose]
def monoidalClosureCongrEquiv (r : HomRel C) :
    Quotient (_root_.HomRel.MonoidalClosure r) ≌ Quotient (HomRel.MonoidalCongruenceClosure r) :=
  congruenceClosureEquiv (_root_.HomRel.MonoidalClosure r)

/-- Definitional equality for `PaperLib.CategoryTheory.Quotient.monoidalClosureCongrEquiv`. -/
theorem monoidalClosureCongrEquiv_def (r : HomRel C) :
    monoidalClosureCongrEquiv r = congruenceClosureEquiv (_root_.HomRel.MonoidalClosure r) := rfl

/-- Forward transition functor of `monoidalClosureCongrEquiv r`. -/
theorem monoidalClosureCongrEquiv_functor (r : HomRel C) :
    (monoidalClosureCongrEquiv r).functor =
      (congruenceClosureEquiv (_root_.HomRel.MonoidalClosure r)).functor := rfl

/-- Inverse transition functor of `monoidalClosureCongrEquiv r`. -/
theorem monoidalClosureCongrEquiv_inverse (r : HomRel C) :
    (monoidalClosureCongrEquiv r).inverse =
      (congruenceClosureEquiv (_root_.HomRel.MonoidalClosure r)).inverse := rfl

/-- Precomposing `(monoidalClosureCongrEquiv r).functor` with `functor (HomRel.MonoidalClosure r)`
recovers `functor (PaperLib.HomRel.MonoidalCongruenceClosure r)`. -/
theorem functor_comp_monoidalClosureCongrEquiv_functor (r : HomRel C) :
    functor (_root_.HomRel.MonoidalClosure r) ⋙ (monoidalClosureCongrEquiv r).functor =
      functor (HomRel.MonoidalCongruenceClosure r) :=
  functor_comp_congruenceClosureEquiv_functor (_root_.HomRel.MonoidalClosure r)

/-- `(monoidalClosureCongrEquiv r).functor` and `.inverse` compose strictly to `𝟭 _`. -/
@[simp]
theorem monoidalClosureCongrEquiv_functor_comp_inverse (r : HomRel C) :
    (monoidalClosureCongrEquiv r).functor ⋙ (monoidalClosureCongrEquiv r).inverse =
      𝟭 (Quotient (_root_.HomRel.MonoidalClosure r)) :=
  congruenceClosureEquiv_functor_comp_inverse (_root_.HomRel.MonoidalClosure r)

/-- `(monoidalClosureCongrEquiv r).inverse` and `.functor` compose strictly to `𝟭 _`. -/
@[simp]
theorem monoidalClosureCongrEquiv_inverse_comp_functor (r : HomRel C) :
    (monoidalClosureCongrEquiv r).inverse ⋙ (monoidalClosureCongrEquiv r).functor =
      𝟭 (Quotient (HomRel.MonoidalCongruenceClosure r)) :=
  congruenceClosureEquiv_inverse_comp_functor (_root_.HomRel.MonoidalClosure r)

/-- Strong monoidal structure on `(monoidalClosureCongrEquiv r).functor`. -/
instance monoidalClosureCongrEquivFunctorMonoidal (r : HomRel C) :
    (monoidalClosureCongrEquiv r).functor.Monoidal :=
  congrEquivFunctorMonoidal (r := _root_.HomRel.MonoidalClosure r)
    (s := HomRel.MonoidalCongruenceClosure r)
    (fun _ _ f g ↦ (HomRel.congruenceClosure_iff_self f g).symm)

/-- Strong monoidal structure on `(monoidalClosureCongrEquiv r).inverse`. -/
instance monoidalClosureCongrEquivInverseMonoidal (r : HomRel C) :
    (monoidalClosureCongrEquiv r).inverse.Monoidal :=
  congrEquivInverseMonoidal (r := _root_.HomRel.MonoidalClosure r)
    (s := HomRel.MonoidalCongruenceClosure r)
    (fun _ _ f g ↦ (HomRel.congruenceClosure_iff_self f g).symm)

/-- `monoidalClosureCongrEquiv r` is a monoidal equivalence of categories. -/
instance isMonoidal_monoidalClosureCongrEquiv (r : HomRel C) :
    (monoidalClosureCongrEquiv r).IsMonoidal :=
  isMonoidal_congrEquiv (r := _root_.HomRel.MonoidalClosure r)
    (s := HomRel.MonoidalCongruenceClosure r)
    (fun _ _ f g ↦ (HomRel.congruenceClosure_iff_self f g).symm)

/-- Over a braided monoidal category, `(monoidalClosureCongrEquiv r).functor` is braided. -/
noncomputable instance monoidalClosureCongrEquivFunctorBraided [BraidedCategory C] (r : HomRel C) :
    (monoidalClosureCongrEquiv r).functor.Braided :=
  congrEquivFunctorBraided (r := _root_.HomRel.MonoidalClosure r)
    (s := HomRel.MonoidalCongruenceClosure r)
    (fun _ _ f g ↦ (HomRel.congruenceClosure_iff_self f g).symm)

/-- Over a braided monoidal category, `(monoidalClosureCongrEquiv r).inverse` is braided. -/
noncomputable instance monoidalClosureCongrEquivInverseBraided [BraidedCategory C] (r : HomRel C) :
    (monoidalClosureCongrEquiv r).inverse.Braided :=
  congrEquivInverseBraided (r := _root_.HomRel.MonoidalClosure r)
    (s := HomRel.MonoidalCongruenceClosure r)
    (fun _ _ f g ↦ (HomRel.congruenceClosure_iff_self f g).symm)

/-- A strong monoidal functor `F : C ⥤ D` respects `HomRel.MonoidalClosure r` iff it respects `r`.
-/
@[simp, grind =]
theorem respects_monoidalClosure_iff {D : Type*} [Category* D] [MonoidalCategory D]
    (r : HomRel C) (F : C ⥤ D) [F.Monoidal] :
    Respects (_root_.HomRel.MonoidalClosure r) F ↔ Respects r F :=
  ⟨fun h _ _ f₁ f₂ hr ↦ h f₁ f₂ (_root_.HomRel.MonoidalClosure.of hr),
    fun h _ _ _ _ hfg ↦ _root_.HomRel.MonoidalClosure.map_eq (fun _ _ u v huv ↦ h u v huv) hfg⟩

/-- A strong monoidal functor `F : C ⥤ D` respects `PaperLib.HomRel.MonoidalCongruenceClosure r` iff
it respects `r`. -/
@[grind =]
theorem respects_monoidalCongruenceClosure_iff {D : Type*} [Category* D] [MonoidalCategory D]
    (r : HomRel C) (F : C ⥤ D) [F.Monoidal] :
    Respects (HomRel.MonoidalCongruenceClosure r) F ↔ Respects r F := by
  rw [HomRel.monoidalCongruenceClosure_def, respects_congruenceClosure_iff,
    respects_monoidalClosure_iff]

/-- Uniqueness of the factorization of an `r`-respecting strong monoidal functor `F : C ⥤ D` through
`functor (HomRel.MonoidalClosure r)` (whose canonical lift `lift (HomRel.MonoidalClosure r) F _`
inherits `(lift _ F _).Monoidal` with `lift_ε` and `lift_μ`). -/
theorem lift_monoidalClosure_unique {D : Type*} [Category* D] [MonoidalCategory D]
    {r : HomRel C} (F : C ⥤ D) [F.Monoidal] (hF : Respects r F)
    (Φ : Quotient (_root_.HomRel.MonoidalClosure r) ⥤ D)
    (hΦ : functor (_root_.HomRel.MonoidalClosure r) ⋙ Φ = F) :
    Φ = lift (_root_.HomRel.MonoidalClosure r) F
      (fun _ _ f₁ f₂ hr ↦ (respects_monoidalClosure_iff r F).mpr hF f₁ f₂ hr) :=
  lift_unique (_root_.HomRel.MonoidalClosure r) F _ Φ hΦ

/-- Every strong monoidal functor `F : C ⥤ D` respecting an arbitrary relation `r : HomRel C`
factors uniquely through `functor (HomRel.MonoidalClosure r)` via `lift (HomRel.MonoidalClosure r)`,
which carries the induced strong monoidal structure with matching `ε` and `μ` (hence is strict
monoidal whenever `F` has identity `ε` and `μ`). -/
theorem existsUnique_lift_monoidalClosure {D : Type*} [Category* D] [MonoidalCategory D]
    {r : HomRel C} (F : C ⥤ D) [F.Monoidal] (hF : Respects r F) :
    ∃! Φ : Quotient (_root_.HomRel.MonoidalClosure r) ⥤ D,
      functor (_root_.HomRel.MonoidalClosure r) ⋙ Φ = F :=
  ⟨lift (_root_.HomRel.MonoidalClosure r) F
      (fun _ _ f₁ f₂ hr ↦ (respects_monoidalClosure_iff r F).mpr hF f₁ f₂ hr),
    lift_spec (_root_.HomRel.MonoidalClosure r) F _,
    lift_monoidalClosure_unique F hF⟩

end MonoidalUniversal

end Monoidal

section Examples

/-- Generating relation on `SingleObj (Multiplicative ℤ)` relating solely `Multiplicative.ofAdd 2`
to `Multiplicative.ofAdd 0`. -/
def intModTwoHomRel : HomRel (SingleObj (Multiplicative ℤ)) :=
  fun _ _ f g ↦ f = Multiplicative.ofAdd (2 : ℤ) ∧ g = Multiplicative.ofAdd (0 : ℤ)

/-- Definitional equality for `PaperLib.CategoryTheory.Quotient.intModTwoHomRel`. -/
theorem intModTwoHomRel_def :
    intModTwoHomRel =
      fun _ _ f g ↦ f = Multiplicative.ofAdd (2 : ℤ) ∧ g = Multiplicative.ofAdd (0 : ℤ) := by rfl

/-- Defining equivalence for `PaperLib.CategoryTheory.Quotient.intModTwoHomRel`. -/
@[grind =]
theorem intModTwoHomRel_iff {X Y : SingleObj (Multiplicative ℤ)} (f g : X ⟶ Y) :
    intModTwoHomRel f g ↔
      f = Multiplicative.ofAdd (2 : ℤ) ∧ g = Multiplicative.ofAdd (0 : ℤ) := by
  exact Iff.rfl

/-- `Multiplicative.ofAdd 4` and `Multiplicative.ofAdd 0` are not directly related by the generator
`intModTwoHomRel`. -/
theorem not_intModTwoHomRel_four_zero :
    ¬ intModTwoHomRel
      (X := SingleObj.star (Multiplicative ℤ)) (Y := SingleObj.star (Multiplicative ℤ))
      (Multiplicative.ofAdd (4 : ℤ)) (Multiplicative.ofAdd (0 : ℤ)) := by
  rw [intModTwoHomRel_iff]; rintro ⟨h, _⟩
  have h42 : (4 : ℤ) = 2 := Multiplicative.ofAdd.injective h; omega

private def modTwoCongr : HomRel (SingleObj (Multiplicative ℤ)) :=
  fun _ _ f g ↦ (2 : ℤ) ∣ @Multiplicative.toAdd ℤ f - @Multiplicative.toAdd ℤ g

private theorem toAdd_singleObj_comp {X Y Z : SingleObj (Multiplicative ℤ)} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    @Multiplicative.toAdd ℤ (f ≫ g) = @Multiplicative.toAdd ℤ g + @Multiplicative.toAdd ℤ f :=
  toAdd_mul (α := ℤ) g f

private instance instCongruenceModTwoCongr : Congruence modTwoCongr where
  comp_left {_ _ _} u {_ _} := fun ⟨k, hk⟩ ↦
    ⟨k, by rw [toAdd_singleObj_comp, toAdd_singleObj_comp]; omega⟩
  comp_right {_ _ _} {_ _} v := fun ⟨k, hk⟩ ↦
    ⟨k, by rw [toAdd_singleObj_comp, toAdd_singleObj_comp]; omega⟩
  equivalence :=
    { refl := fun _ ↦ ⟨0, by omega⟩
      symm := fun ⟨k, hk⟩ ↦ ⟨-k, by omega⟩
      trans := fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, by omega⟩ }

/-- On `SingleObj (Multiplicative ℤ)`, two morphisms `Multiplicative.ofAdd m` and
`Multiplicative.ofAdd n` lie in `PaperLib.HomRel.CongruenceClosure intModTwoHomRel` if and only if
`2 ∣ m - n`. -/
theorem congruenceClosure_intModTwoHomRel_iff (m n : ℤ) :
    HomRel.CongruenceClosure intModTwoHomRel
      (X := SingleObj.star (Multiplicative ℤ)) (Y := SingleObj.star (Multiplicative ℤ))
      (Multiplicative.ofAdd m) (Multiplicative.ofAdd n) ↔ (2 : ℤ) ∣ m - n := by
  let s := SingleObj.star (Multiplicative ℤ)
  constructor
  · exact HomRel.CongruenceClosure.imp (s := modTwoCongr)
      (fun _ _ _ _ ⟨hf, hg⟩ ↦ ⟨1, by subst hf hg; rfl⟩)
  · rintro ⟨k, hk⟩
    have hm : m = n + 2 * k := by omega
    subst hm; clear hk
    rw [HomRel.congruenceClosure_iff_map_eq]
    have hstep : ∀ x : ℤ,
        (functor intModTwoHomRel).map (X := s) (Y := s) (Multiplicative.ofAdd (x + 2)) =
          (functor intModTwoHomRel).map (X := s) (Y := s) (Multiplicative.ofAdd x) := fun x ↦ by
      let f₂ : s ⟶ s := Multiplicative.ofAdd 2
      let f₀ : s ⟶ s := Multiplicative.ofAdd 0
      let fx : s ⟶ s := Multiplicative.ofAdd x
      have h₂₀ : (functor intModTwoHomRel).map f₂ = (functor intModTwoHomRel).map f₀ :=
        _root_.CategoryTheory.Quotient.sound intModTwoHomRel ⟨rfl, rfl⟩
      have hcomp : (Multiplicative.ofAdd (x + 2) : s ⟶ s) = f₂ ≫ fx :=
        ofAdd_add x 2
      have hcomp₀ : fx = f₀ ≫ fx :=
        (mul_one (Multiplicative.ofAdd x)).symm
      rw [hcomp, Functor.map_comp, h₂₀, ← Functor.map_comp, ← hcomp₀]
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      have hi : n + 2 * ((i : ℤ) + 1) = (n + 2 * (i : ℤ)) + 2 := by omega
      rw [hi, hstep, ih]
    | pred i ih =>
      have hi : (n + 2 * (-(i : ℤ) - 1)) + 2 = n + 2 * (-(i : ℤ)) := by omega
      rw [← hstep, hi, ih]

/-- `Multiplicative.ofAdd 4` and `Multiplicative.ofAdd 0` lie in the congruence closure of
`intModTwoHomRel`, showing that `PaperLib.HomRel.CongruenceClosure` strictly extends
`intModTwoHomRel`. -/
theorem congruenceClosure_intModTwoHomRel_four_zero :
    HomRel.CongruenceClosure intModTwoHomRel
      (X := SingleObj.star (Multiplicative ℤ)) (Y := SingleObj.star (Multiplicative ℤ))
      (Multiplicative.ofAdd (4 : ℤ)) (Multiplicative.ofAdd (0 : ℤ)) :=
  (congruenceClosure_intModTwoHomRel_iff 4 0).mpr ⟨2, rfl⟩

/-- Parity monoid homomorphism `Multiplicative ℤ →* ℤˣ` sending `x` to `(-1) ^ toAdd x`. -/
def intParityHom : Multiplicative ℤ →* ℤˣ where
  toFun x := (-1 : ℤˣ) ^ Multiplicative.toAdd x
  map_one' := by simp
  map_mul' x y := by rw [toAdd_mul, zpow_add]

/-- Definitional equality for the underlying function of `intParityHom`. -/
theorem intParityHom_toFun :
    intParityHom.toFun = fun x : Multiplicative ℤ ↦ (-1 : ℤˣ) ^ Multiplicative.toAdd x := by rfl

/-- Evaluating `intParityHom` on `x` computes `(-1) ^ Multiplicative.toAdd x` in `ℤˣ`. -/
@[simp, grind =]
theorem intParityHom_apply (x : Multiplicative ℤ) :
    intParityHom x = (-1 : ℤˣ) ^ Multiplicative.toAdd x := by rfl

/-- Functor `SingleObj (Multiplicative ℤ) ⥤ SingleObj ℤˣ` induced by `intParityHom`. -/
def paritySingleObjFunctor : SingleObj (Multiplicative ℤ) ⥤ SingleObj ℤˣ :=
  SingleObj.mapHom (Multiplicative ℤ) ℤˣ intParityHom

/-- Definitional equality for `PaperLib.CategoryTheory.Quotient.paritySingleObjFunctor`. -/
theorem paritySingleObjFunctor_def :
    paritySingleObjFunctor = SingleObj.mapHom (Multiplicative ℤ) ℤˣ intParityHom := by rfl

/-- `paritySingleObjFunctor` respects `intModTwoHomRel`. -/
theorem respects_paritySingleObjFunctor : Respects intModTwoHomRel paritySingleObjFunctor := by
  rintro _ _ _ _ ⟨rfl, rfl⟩
  change intParityHom (Multiplicative.ofAdd (2 : ℤ)) = intParityHom (Multiplicative.ofAdd (0 : ℤ))
  ext; simp

/-- The identity functor on `SingleObj (Multiplicative ℤ)` does not respect `intModTwoHomRel`. -/
theorem not_respects_id_intModTwoHomRel :
    ¬ Respects intModTwoHomRel (𝟭 (SingleObj (Multiplicative ℤ))) := by
  intro h
  have h20 :
      (Multiplicative.ofAdd (2 : ℤ) :
        SingleObj.star (Multiplicative ℤ) ⟶ SingleObj.star (Multiplicative ℤ)) =
      Multiplicative.ofAdd (0 : ℤ) :=
    @h (SingleObj.star (Multiplicative ℤ)) (SingleObj.star (Multiplicative ℤ))
      (Multiplicative.ofAdd (2 : ℤ)) (Multiplicative.ofAdd (0 : ℤ)) ⟨rfl, rfl⟩
  have h20' : (2 : ℤ) = 0 := Multiplicative.ofAdd.injective h20; omega

/-- `Multiplicative.ofAdd 1` and `Multiplicative.ofAdd 0` are not identified in the congruence
closure of `intModTwoHomRel`. -/
theorem not_congruenceClosure_intModTwoHomRel_one_zero :
    ¬ HomRel.CongruenceClosure intModTwoHomRel
      (X := SingleObj.star (Multiplicative ℤ)) (Y := SingleObj.star (Multiplicative ℤ))
      (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (0 : ℤ)) := by
  rw [congruenceClosure_intModTwoHomRel_iff]; omega

end Examples

end CategoryTheory.Quotient

end PaperLib
