module

public import PaperLib.CategoryTheory.MorphismProperty.RegularFactorization

/-!
# Proper Factorization Systems and Quotient Well-Foundedness

This module develops Freyd–Kelly proper factorization systems (`IsProperFactorization`) on arbitrary
categories, extremal monomorphisms (`ExtremalMono`) and the morphism properties of extremal
epimorphisms and extremal monomorphisms, the poset `QuotientPoset W₁ X` of `W₁`-quotients of an
object `X`, and `W₁`-quotient well-foundedness (`IsQuotientWellFounded`).

## Main definitions
- `PaperLib.CategoryTheory.ExtremalMono`: extremal monomorphisms dual to
  `CategoryTheory.ExtremalEpi`.
- `PaperLib.CategoryTheory.MorphismProperty.extremalEpimorphisms`,
  `PaperLib.CategoryTheory.MorphismProperty.extremalMonomorphisms`: the morphism properties of
  extremal epimorphisms and extremal monomorphisms.
- `PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization`: Freyd–Kelly proper
  factorization systems `(W₁, W₂)`, i.e. orthogonal factorization systems with
  `W₁ ≤ epimorphisms C` and `W₂ ≤ monomorphisms C`.
- `PaperLib.CategoryTheory.MorphismProperty.WQuotientRep`,
  `PaperLib.CategoryTheory.MorphismProperty.QuotientPoset`,
  `PaperLib.CategoryTheory.MorphismProperty.QuotientPoset.mk`,
  `PaperLib.CategoryTheory.MorphismProperty.QuotientPoset.orderEmbeddingOfLE`: the poset of
  `W₁`-quotients of an object `X` with greatest element `𝟙 X` and functorial order embeddings along
  inclusions `W₁ ≤ W₁'`.
- `PaperLib.CategoryTheory.MorphismProperty.IsQuotientWellFounded`: well-foundedness of the strict
  coarsening order `<` on `QuotientPoset W₁ X` for every object `X`.

## Main results
- `PaperLib.CategoryTheory.extremalMono_iff_extremalEpi_op`,
  `PaperLib.CategoryTheory.extremalEpi_iff_extremalMono_op`,
  `PaperLib.CategoryTheory.ExtremalMono.mk_of_hasCoequalizers`,
  `PaperLib.CategoryTheory.extremalMono_iff_strongMono_of_hasPushouts`,
  `PaperLib.CategoryTheory.isIso_of_extremalEpi_of_mono`,
  `PaperLib.CategoryTheory.isIso_of_epi_of_extremalMono`: duality, pushout/coequalizer
  characterizations, and isomorphism criteria for extremal morphisms.
- `PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization.extremalEpimorphisms_le_left`,
  `PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization.extremalMonomorphisms_le_right`,
  `PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization.of_comp_left`,
  `PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization.of_comp_right`,
  `PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization.op`,
  `PaperLib.CategoryTheory.MorphismProperty.IsProperFactorization.unop`: automatic containment of
  extremal epimorphisms and monomorphisms, Freyd–Kelly unconditional cancellation laws, and
  opposite-category duality.
- `PaperLib.CategoryTheory.MorphismProperty.isProperFactorization_isomorphisms_top_iff`,
  `PaperLib.CategoryTheory.MorphismProperty.isProperFactorization_top_isomorphisms_iff`,
  `PaperLib.CategoryTheory.MorphismProperty.isProperFactorization_epimorphisms_monomorphisms_iff`,
  `PaperLib.CategoryTheory.MorphismProperty.strongEpimorphisms_eq_extremalEpimorphisms`,
  `PaperLib.CategoryTheory.MorphismProperty.strongMonomorphisms_eq_extremalMonomorphisms`:
  characterizations of canonical proper factorization systems (including strong epi–mono and
  epi–strong mono) and induced coincidences of strong and extremal morphism classes.
- `PaperLib.CategoryTheory.MorphismProperty.QuotientPoset.mk_eq_mk_iff_of_le_epimorphisms`,
  `PaperLib.CategoryTheory.MorphismProperty.QuotientPoset.mk_lt_top_iff_of_le_epimorphisms`,
  `PaperLib.CategoryTheory.MorphismProperty.IsQuotientWellFounded.of_finite`,
  `PaperLib.CategoryTheory.MorphismProperty.IsQuotientWellFounded.of_le`: quotient poset
  identities, characterization of strict quotients as non-isomorphisms, and well-foundedness
  criteria.
- `PaperLib.CategoryTheory.MorphismProperty.monomorphisms_eq_top_of_isThin`,
  `PaperLib.CategoryTheory.MorphismProperty.epimorphisms_eq_top_of_isThin`,
  `PaperLib.CategoryTheory.MorphismProperty.not_balanced_of_isThin_of_not_isIso`,
  `PaperLib.CategoryTheory.MorphismProperty.fin2_properFactorization_separation`,
  `PaperLib.CategoryTheory.MorphismProperty.not_isQuotientWellFounded_epimorphisms_type`:
  separation of proper factorizability from balancedness on thin categories (witnessed on `Fin 2`)
  and non-well-foundedness of epimorphism quotients on `Type`.

## References
- Peter J. Freyd and G. M. Kelly, *Categories of continuous functors, I*,
  J. Pure Appl. Algebra 2 (1972), no. 3, 169–191, DOI 10.1016/0022-4049(72)90001-1.
- Jiří Adámek, Horst Herrlich, and George E. Strecker, *Abstract and Concrete Categories: The Joy
  of Cats*, John Wiley & Sons, New York, 1990, ISBN 0-471-60922-6.
- Francis Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia
  of Mathematics and its Applications 50, Cambridge University Press, 1994,
  DOI 10.1017/cbo9780511525858.
- Saunders Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics 5, Springer-Verlag, New York, 1998, DOI 10.1007/978-1-4757-4721-8.
-/

public section

universe v u

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits
  Opposite _root_.CategoryTheory.MorphismProperty

namespace PaperLib.CategoryTheory

section ExtremalMorphisms

variable {C : Type u} [Category.{v} C]

/-- An extremal monomorphism `f : X ⟶ Y` is a monomorphism which does not factor through any proper
quotient of `X`: in every factorization `p ≫ i = f` through an epimorphism `p`, `p` is an
isomorphism. -/
class ExtremalMono {X Y : C} (f : X ⟶ Y) : Prop where
  /-- Every extremal monomorphism is a monomorphism. -/
  mono : Mono f
  /-- In any factorization `p ≫ i = f` with `Epi p`, the left factor `p` is an isomorphism. -/
  isIso (f) {Z : C} (p : X ⟶ Z) (i : Z ⟶ Y) (fac : p ≫ i = f) [Epi p] : IsIso p

/-- An extremal monomorphism is in particular a monomorphism (scoped instance to avoid global
orphan instances on `CategoryTheory.Mono`). -/
@[expose]
scoped instance ExtremalMono.toMono {X Y : C} (f : X ⟶ Y) [hf : ExtremalMono f] : Mono f :=
  hf.mono

/-- In a category with coequalizers, a morphism `f : X ⟶ Y` whose epimorphic left factors are all
isomorphisms is automatically a monomorphism and hence an extremal monomorphism. -/
theorem ExtremalMono.mk_of_hasCoequalizers [HasCoequalizers C] {X Y : C} (f : X ⟶ Y)
    (hf : ∀ ⦃Z : C⦄ (p : X ⟶ Z) (i : Z ⟶ Y) (_ : p ≫ i = f) [Epi p], IsIso p) :
    ExtremalMono f where
  mono := ⟨fun {Z} g h w ↦ by
    have : IsIso (coequalizer.π g h) := hf (coequalizer.π g h) (coequalizer.desc f w) (by simp)
    rw [← cancel_mono (coequalizer.π g h), coequalizer.condition]⟩
  isIso {_} p i fac := hf p i fac

/-- The opposite of an extremal epimorphism in `C` is an extremal monomorphism in `Cᵒᵖ`. -/
@[expose]
instance ExtremalEpi.op {X Y : C} (f : X ⟶ Y) [ExtremalEpi f] : ExtremalMono f.op where
  mono := inferInstance
  isIso {_} p i fac _ := by
    have : IsIso p.unop :=
      ExtremalEpi.isIso f i.unop p.unop (Quiver.Hom.op_inj (by simpa using fac))
    exact inferInstanceAs (IsIso p.unop.op)

/-- The opposite of an extremal monomorphism in `C` is an extremal epimorphism in `Cᵒᵖ`. -/
@[expose]
scoped instance ExtremalMono.op {X Y : C} (f : X ⟶ Y) [ExtremalMono f] : ExtremalEpi f.op where
  isIso {_} p i fac _ := by
    have : IsIso i.unop :=
      ExtremalMono.isIso f i.unop p.unop (Quiver.Hom.op_inj (by simpa using fac))
    exact inferInstanceAs (IsIso i.unop.op)

/-- Un-oppositing an extremal epimorphism in `Cᵒᵖ` yields an extremal monomorphism in `C`. -/
@[expose]
instance ExtremalEpi.unop {X Y : Cᵒᵖ} (f : X ⟶ Y) [ExtremalEpi f] : ExtremalMono f.unop where
  mono := inferInstance
  isIso {_} p i fac _ := by
    have : IsIso p.op :=
      ExtremalEpi.isIso f i.op p.op (Quiver.Hom.unop_inj (by simpa using fac))
    exact isIso_of_op p

/-- Un-oppositing an extremal monomorphism in `Cᵒᵖ` yields an extremal epimorphism in `C`. -/
@[expose]
scoped instance ExtremalMono.unop {X Y : Cᵒᵖ} (f : X ⟶ Y) [ExtremalMono f] :
    ExtremalEpi f.unop where
  isIso {_} p i fac _ := by
    have : IsIso i.op :=
      ExtremalMono.isIso f i.op p.op (Quiver.Hom.unop_inj (by simpa using fac))
    exact isIso_of_op i

/-- `f : X ⟶ Y` is an extremal monomorphism in `C` if and only if `f.op` is an extremal
epimorphism in `Cᵒᵖ`. -/
theorem extremalMono_iff_extremalEpi_op {X Y : C} (f : X ⟶ Y) :
    ExtremalMono f ↔ ExtremalEpi f.op :=
  ⟨fun _ ↦ ExtremalMono.op f, fun _ ↦ inferInstanceAs (ExtremalMono f.op.unop)⟩

/-- `f : X ⟶ Y` is an extremal epimorphism in `C` if and only if `f.op` is an extremal
monomorphism in `Cᵒᵖ`. -/
theorem extremalEpi_iff_extremalMono_op {X Y : C} (f : X ⟶ Y) :
    ExtremalEpi f ↔ ExtremalMono f.op :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ ExtremalMono.unop f.op⟩

/-- `f.op` is an extremal epimorphism in `Cᵒᵖ` if and only if `f` is an extremal monomorphism in
`C`. -/
@[grind =]
theorem extremalEpi_op_iff {X Y : C} (f : X ⟶ Y) :
    ExtremalEpi f.op ↔ ExtremalMono f :=
  (extremalMono_iff_extremalEpi_op f).symm

/-- `f.op` is an extremal monomorphism in `Cᵒᵖ` if and only if `f` is an extremal epimorphism in
`C`. -/
@[grind =]
theorem extremalMono_op_iff {X Y : C} (f : X ⟶ Y) :
    ExtremalMono f.op ↔ ExtremalEpi f :=
  (extremalEpi_iff_extremalMono_op f).symm

/-- `f.unop` is an extremal epimorphism in `C` if and only if `f` is an extremal monomorphism in
`Cᵒᵖ`. -/
@[grind =]
theorem extremalEpi_unop_iff {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    ExtremalEpi f.unop ↔ ExtremalMono f :=
  ⟨fun _ ↦ inferInstanceAs (ExtremalMono f.unop.op), fun _ ↦ ExtremalMono.unop f⟩

/-- `f.unop` is an extremal monomorphism in `C` if and only if `f` is an extremal epimorphism in
`Cᵒᵖ`. -/
@[grind =]
theorem extremalMono_unop_iff {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    ExtremalMono f.unop ↔ ExtremalEpi f :=
  ⟨fun _ ↦ ExtremalMono.op f.unop, fun _ ↦ inferInstance⟩

/-- Every strong monomorphism is an extremal monomorphism. -/
@[expose]
instance instExtremalMonoOfStrongMono {X Y : C} (f : X ⟶ Y) [StrongMono f] : ExtremalMono f where
  mono := inferInstance
  isIso {_} p i fac _ := by
    have sq : CommSq (𝟙 X) p f i := ⟨by rw [id_comp, fac]⟩
    exact ⟨sq.lift, by simp, by simp [← cancel_epi p]⟩

/-- In a category with pushouts, extremal monomorphisms coincide with strong monomorphisms. -/
theorem extremalMono_iff_strongMono_of_hasPushouts [HasPushouts C] {X Y : C} (f : X ⟶ Y) :
    ExtremalMono f ↔ StrongMono f := by
  rw [extremalMono_iff_extremalEpi_op, extremalEpi_iff_strongEpi_of_hasPullbacks, strongEpi_op_iff]

/-- Any morphism that is both an extremal epimorphism and a monomorphism is an isomorphism. -/
theorem isIso_of_extremalEpi_of_mono {X Y : C} (f : X ⟶ Y) [ExtremalEpi f] [Mono f] : IsIso f :=
  ExtremalEpi.isIso f (𝟙 X) f (id_comp f)

/-- Any morphism that is both an epimorphism and an extremal monomorphism is an isomorphism. -/
theorem isIso_of_epi_of_extremalMono {X Y : C} (f : X ⟶ Y) [Epi f] [ExtremalMono f] : IsIso f :=
  ExtremalMono.isIso f f (𝟙 Y) (comp_id f)

end ExtremalMorphisms

namespace MorphismProperty

section ExtremalMorphismProperties

/-- The `MorphismProperty C` satisfied by extremal epimorphisms in `C`. -/
@[expose]
def extremalEpimorphisms (C : Type u) [Category.{v} C] : MorphismProperty C :=
  fun _ _ f ↦ ExtremalEpi f

/-- The `MorphismProperty C` satisfied by extremal monomorphisms in `C`. -/
@[expose]
def extremalMonomorphisms (C : Type u) [Category.{v} C] : MorphismProperty C :=
  fun _ _ f ↦ ExtremalMono f

/-- Definitional unfolding of `MorphismProperty.extremalEpimorphisms`. -/
lemma extremalEpimorphisms_def (C : Type u) [Category.{v} C] :
    extremalEpimorphisms C = fun _ _ f ↦ ExtremalEpi f := rfl

/-- Definitional unfolding of `MorphismProperty.extremalMonomorphisms`. -/
lemma extremalMonomorphisms_def (C : Type u) [Category.{v} C] :
    extremalMonomorphisms C = fun _ _ f ↦ ExtremalMono f := rfl

variable {C : Type u} [Category.{v} C]

/-- Membership in `extremalEpimorphisms C` is equivalent to `ExtremalEpi`. -/
@[simp, grind =]
theorem extremalEpimorphisms.iff {X Y : C} (f : X ⟶ Y) :
    extremalEpimorphisms C f ↔ ExtremalEpi f := Iff.rfl

/-- Membership in `extremalMonomorphisms C` is equivalent to `ExtremalMono`. -/
@[simp, grind =]
theorem extremalMonomorphisms.iff {X Y : C} (f : X ⟶ Y) :
    extremalMonomorphisms C f ↔ ExtremalMono f := Iff.rfl

/-- Typeclass inference helper for membership in `extremalEpimorphisms C`. -/
theorem extremalEpimorphisms.infer_property {X Y : C} (f : X ⟶ Y) [hf : ExtremalEpi f] :
    extremalEpimorphisms C f := hf

/-- Typeclass inference helper for membership in `extremalMonomorphisms C`. -/
theorem extremalMonomorphisms.infer_property {X Y : C} (f : X ⟶ Y) [hf : ExtremalMono f] :
    extremalMonomorphisms C f := hf

/-- Every strong epimorphism is an extremal epimorphism. -/
theorem strongEpimorphisms_le_extremalEpimorphisms :
    strongEpimorphisms C ≤ extremalEpimorphisms C :=
  fun _ _ f (_ : StrongEpi f) ↦ extremalEpimorphisms.infer_property f

/-- Every extremal epimorphism is an epimorphism. -/
theorem extremalEpimorphisms_le_epimorphisms :
    extremalEpimorphisms C ≤ epimorphisms C :=
  fun _ _ _ hf ↦ hf.toEpi

/-- Every isomorphism is an extremal epimorphism. -/
theorem isomorphisms_le_extremalEpimorphisms :
    isomorphisms C ≤ extremalEpimorphisms C :=
  isomorphisms_le_strongEpimorphisms.trans strongEpimorphisms_le_extremalEpimorphisms

/-- Every strong monomorphism is an extremal monomorphism. -/
theorem strongMonomorphisms_le_extremalMonomorphisms :
    strongMonomorphisms C ≤ extremalMonomorphisms C :=
  fun _ _ f (_ : StrongMono f) ↦ extremalMonomorphisms.infer_property f

/-- Every extremal monomorphism is a monomorphism. -/
theorem extremalMonomorphisms_le_monomorphisms :
    extremalMonomorphisms C ≤ monomorphisms C :=
  fun _ _ _ hf ↦ hf.mono

/-- Every isomorphism is an extremal monomorphism. -/
theorem isomorphisms_le_extremalMonomorphisms :
    isomorphisms C ≤ extremalMonomorphisms C :=
  isomorphisms_le_strongMonomorphisms.trans strongMonomorphisms_le_extremalMonomorphisms

/-- A morphism is both an extremal epimorphism and a monomorphism if and only if it is an
isomorphism. -/
@[simp, grind =]
theorem extremalEpimorphisms_inf_monomorphisms :
    extremalEpimorphisms C ⊓ monomorphisms C = isomorphisms C :=
  le_antisymm
    (fun _ _ f ⟨(_ : ExtremalEpi f), (_ : Mono f)⟩ ↦ isIso_of_extremalEpi_of_mono f)
    (le_inf isomorphisms_le_extremalEpimorphisms
      (isomorphisms_le_of_containsIdentities (monomorphisms C)))

/-- A morphism is both an epimorphism and an extremal monomorphism if and only if it is an
isomorphism. -/
@[simp, grind =]
theorem epimorphisms_inf_extremalMonomorphisms :
    epimorphisms C ⊓ extremalMonomorphisms C = isomorphisms C :=
  le_antisymm
    (fun _ _ f ⟨(_ : Epi f), (_ : ExtremalMono f)⟩ ↦ isIso_of_epi_of_extremalMono f)
    (le_inf (isomorphisms_le_of_containsIdentities (epimorphisms C))
      isomorphisms_le_extremalMonomorphisms)

/-- The opposite of `extremalEpimorphisms C` is `extremalMonomorphisms Cᵒᵖ`. -/
@[simp, grind =]
theorem extremalEpimorphisms_op :
    (extremalEpimorphisms C).op = extremalMonomorphisms Cᵒᵖ := by
  ext _ _ f
  exact extremalEpi_unop_iff f

/-- The opposite of `extremalMonomorphisms C` is `extremalEpimorphisms Cᵒᵖ`. -/
@[simp, grind =]
theorem extremalMonomorphisms_op :
    (extremalMonomorphisms C).op = extremalEpimorphisms Cᵒᵖ := by
  ext _ _ f
  exact extremalMono_unop_iff f

/-- Un-oppositing `extremalEpimorphisms Cᵒᵖ` yields `extremalMonomorphisms C`. -/
@[simp, grind =]
theorem extremalEpimorphisms_unop :
    (extremalEpimorphisms Cᵒᵖ).unop = extremalMonomorphisms C := by
  ext _ _ f
  exact extremalEpi_op_iff f

/-- Un-oppositing `extremalMonomorphisms Cᵒᵖ` yields `extremalEpimorphisms C`. -/
@[simp, grind =]
theorem extremalMonomorphisms_unop :
    (extremalMonomorphisms Cᵒᵖ).unop = extremalEpimorphisms C := by
  ext _ _ f
  exact extremalMono_op_iff f

/-- `extremalEpimorphisms C` contains all identity morphisms. -/
@[expose]
instance instContainsIdentitiesExtremalEpimorphisms :
    (extremalEpimorphisms C).ContainsIdentities where
  id_mem X := extremalEpimorphisms.infer_property (𝟙 X)

/-- `extremalMonomorphisms C` contains all identity morphisms. -/
@[expose]
instance instContainsIdentitiesExtremalMonomorphisms :
    (extremalMonomorphisms C).ContainsIdentities where
  id_mem X := extremalMonomorphisms.infer_property (𝟙 X)

/-- `extremalEpimorphisms C` is invariant under arrow isomorphisms. -/
@[expose]
instance instRespectsIsoExtremalEpimorphisms :
    (extremalEpimorphisms C).RespectsIso where
  precomp e (_ : IsIso e) f (_ : ExtremalEpi f) :=
    { isIso := fun {_} p i fac _ ↦
        ExtremalEpi.isIso f (inv e ≫ p) i (by rw [assoc, fac, IsIso.inv_hom_id_assoc]) }
  postcomp e (_ : IsIso e) f (_ : ExtremalEpi f) :=
    { isIso := fun {_} p i fac _ ↦ by
        have : Mono (i ≫ inv e) := mono_comp _ _
        have : IsIso (i ≫ inv e) :=
          ExtremalEpi.isIso f p (i ≫ inv e) (by rw [← assoc, fac, assoc, IsIso.hom_inv_id, comp_id])
        exact IsIso.of_isIso_comp_right i (inv e) }

/-- `extremalMonomorphisms C` is invariant under arrow isomorphisms. -/
@[expose]
instance instRespectsIsoExtremalMonomorphisms :
    (extremalMonomorphisms C).RespectsIso := by
  rw [← extremalEpimorphisms_unop]
  infer_instance

end ExtremalMorphismProperties

section ProperFactorizationSystems

variable {C : Type u} [Category.{v} C]

/-- Two morphism classes `W₁` and `W₂` on a category `C` form a proper factorization system (in the
sense of Freyd–Kelly) if `(W₁, W₂)` is an orthogonal factorization system with
`W₁ ≤ epimorphisms C` and `W₂ ≤ monomorphisms C`. -/
class IsProperFactorization (W₁ W₂ : MorphismProperty C) :
    Prop extends IsOrthogonalFactorization W₁ W₂ where
  /-- Every morphism in the left class `W₁` is an epimorphism. -/
  le_epimorphisms : W₁ ≤ epimorphisms C
  /-- Every morphism in the right class `W₂` is a monomorphism. -/
  le_monomorphisms : W₂ ≤ monomorphisms C

/-- Characterization of `IsProperFactorization W₁ W₂` as an orthogonal factorization system whose
left class consists of epimorphisms and whose right class consists of monomorphisms. -/
@[grind =]
theorem isProperFactorization_iff (W₁ W₂ : MorphismProperty C) :
    IsProperFactorization W₁ W₂ ↔
      IsOrthogonalFactorization W₁ W₂ ∧ W₁ ≤ epimorphisms C ∧ W₂ ≤ monomorphisms C :=
  ⟨fun h ↦ ⟨h.toIsOrthogonalFactorization, h.le_epimorphisms, h.le_monomorphisms⟩,
   fun ⟨horth, hepi, hmono⟩ ↦
     { toIsOrthogonalFactorization := horth
       le_epimorphisms := hepi
       le_monomorphisms := hmono }⟩

namespace IsProperFactorization

/-- Constructs an `IsProperFactorization` from `HasFactorization W₁ W₂`, arrow retract stability,
`W₁ ≤ epimorphisms C`, `W₂ ≤ monomorphisms C`, and diagonal lifting (uniqueness is automatic from
`W₁ ≤ epimorphisms C`). -/
theorem mk' (W₁ W₂ : MorphismProperty C) [HasFactorization W₁ W₂]
    [W₁.IsStableUnderRetracts] [W₂.IsStableUnderRetracts]
    (hepi : W₁ ≤ epimorphisms C) (hmono : W₂ ≤ monomorphisms C)
    (hlift : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y),
      W₁ i → W₂ p → HasLiftingProperty i p) :
    IsProperFactorization W₁ W₂ where
  toIsOrthogonalFactorization :=
    IsOrthogonalFactorization.mk' W₁ W₂ fun i p hi hp ↦ by
      have : Epi i := hepi i hi
      have : HasLiftingProperty i p := hlift i p hi hp
      exact HasUniqueLiftingProperty.of_epi i p
  le_epimorphisms := hepi
  le_monomorphisms := hmono

/-- Every morphism in the left class `W₁` of a proper factorization system is an epimorphism. -/
theorem epi_of_mem_left {W₁ W₂ : MorphismProperty C} [IsProperFactorization W₁ W₂]
    {X Y : C} {f : X ⟶ Y} (hf : W₁ f) : Epi f :=
  le_epimorphisms (W₂ := W₂) f hf

/-- Every morphism in the right class `W₂` of a proper factorization system is a monomorphism. -/
theorem mono_of_mem_right {W₁ W₂ : MorphismProperty C} [IsProperFactorization W₁ W₂]
    {X Y : C} {f : X ⟶ Y} (hf : W₂ f) : Mono f :=
  le_monomorphisms (W₁ := W₁) f hf

/-- Every extremal epimorphism belongs to the left class `W₁` of any proper factorization system
`(W₁, W₂)` on `C`. -/
theorem mem_left_of_extremalEpi {W₁ W₂ : MorphismProperty C} [IsProperFactorization W₁ W₂]
    {X Y : C} (f : X ⟶ Y) [ExtremalEpi f] : W₁ f := by
  let d := factorizationData W₁ W₂ f
  have : Mono d.p := mono_of_mem_right (W₁ := W₁) d.hp
  have : IsIso d.p := ExtremalEpi.isIso f d.i d.p d.fac
  exact d.mem_left_iff_isIso_p.mpr this

/-- In any proper factorization system `(W₁, W₂)` on `C`, `extremalEpimorphisms C ≤ W₁`. -/
theorem extremalEpimorphisms_le_left (W₁ W₂ : MorphismProperty C) [IsProperFactorization W₁ W₂] :
    extremalEpimorphisms C ≤ W₁ :=
  fun _ _ f (_ : ExtremalEpi f) ↦ mem_left_of_extremalEpi (W₂ := W₂) f

/-- In any proper factorization system `(W₁, W₂)` on `C`, `strongEpimorphisms C ≤ W₁`. -/
theorem strongEpimorphisms_le_left (W₁ W₂ : MorphismProperty C) [IsProperFactorization W₁ W₂] :
    strongEpimorphisms C ≤ W₁ :=
  strongEpimorphisms_le_extremalEpimorphisms.trans (extremalEpimorphisms_le_left W₁ W₂)

/-- Every extremal monomorphism belongs to the right class `W₂` of any proper factorization system
`(W₁, W₂)` on `C`. -/
theorem mem_right_of_extremalMono {W₁ W₂ : MorphismProperty C} [IsProperFactorization W₁ W₂]
    {X Y : C} (f : X ⟶ Y) [ExtremalMono f] : W₂ f := by
  let d := factorizationData W₁ W₂ f
  have : Epi d.i := epi_of_mem_left (W₂ := W₂) d.hi
  have : IsIso d.i := ExtremalMono.isIso f d.i d.p d.fac
  exact d.mem_right_iff_isIso_i.mpr this

/-- In any proper factorization system `(W₁, W₂)` on `C`, `extremalMonomorphisms C ≤ W₂`. -/
theorem extremalMonomorphisms_le_right (W₁ W₂ : MorphismProperty C) [IsProperFactorization W₁ W₂] :
    extremalMonomorphisms C ≤ W₂ :=
  fun _ _ f (_ : ExtremalMono f) ↦ mem_right_of_extremalMono (W₁ := W₁) f

/-- In any proper factorization system `(W₁, W₂)` on `C`, `strongMonomorphisms C ≤ W₂`. -/
theorem strongMonomorphisms_le_right (W₁ W₂ : MorphismProperty C) [IsProperFactorization W₁ W₂] :
    strongMonomorphisms C ≤ W₂ :=
  strongMonomorphisms_le_extremalMonomorphisms.trans (extremalMonomorphisms_le_right W₁ W₂)

/-- Freyd–Kelly unconditional right cancellation for the left class `W₁` of a proper factorization
system: if `f ≫ g ∈ W₁`, then `g ∈ W₁` (without requiring `f ∈ W₁`). -/
theorem of_comp_left {W₁ W₂ : MorphismProperty C} [IsProperFactorization W₁ W₂]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hfg : W₁ (f ≫ g)) : W₁ g := by
  let dg := factorizationData W₁ W₂ g
  have : HasUniqueLiftingProperty (f ≫ g) dg.p :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem (f ≫ g) dg.p hfg dg.hp
  have sq : CommSq (f ≫ dg.i) (f ≫ g) dg.p (𝟙 Z) :=
    ⟨by rw [assoc, dg.fac, comp_id]⟩
  have : Mono dg.p := mono_of_mem_right (W₁ := W₁) dg.hp
  have hiso : IsIso dg.p :=
    ⟨sq.lift,
      (cancel_mono dg.p).mp (by rw [assoc, sq.fac_right, comp_id, id_comp]),
      sq.fac_right⟩
  exact dg.mem_left_iff_isIso_p.mpr hiso

/-- In a proper factorization system `(W₁, W₂)`, `W₁` satisfies `HasOfPrecompProperty` against all
morphisms `⊤`. -/
theorem hasOfPrecompProperty_top_left (W₁ W₂ : MorphismProperty C) [IsProperFactorization W₁ W₂] :
    W₁.HasOfPrecompProperty ⊤ where
  of_precomp _ _ _ hfg := of_comp_left (W₂ := W₂) hfg

/-- Freyd–Kelly unconditional left cancellation for the right class `W₂` of a proper factorization
system: if `f ≫ g ∈ W₂`, then `f ∈ W₂` (without requiring `g ∈ W₂`). -/
theorem of_comp_right {W₁ W₂ : MorphismProperty C} [IsProperFactorization W₁ W₂]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hfg : W₂ (f ≫ g)) : W₂ f := by
  let df := factorizationData W₁ W₂ f
  have : HasUniqueLiftingProperty df.i (f ≫ g) :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem df.i (f ≫ g) df.hi hfg
  have sq : CommSq (𝟙 X) df.i (f ≫ g) (df.p ≫ g) :=
    ⟨by rw [id_comp, ← assoc, df.fac]⟩
  have : Epi df.i := epi_of_mem_left (W₂ := W₂) df.hi
  have hiso : IsIso df.i :=
    ⟨sq.lift,
      sq.fac_left,
      (cancel_epi df.i).mp (by rw [← assoc, sq.fac_left, id_comp, comp_id])⟩
  exact df.mem_right_iff_isIso_i.mpr hiso

/-- In a proper factorization system `(W₁, W₂)`, `W₂` satisfies `HasOfPostcompProperty` against all
morphisms `⊤`. -/
theorem hasOfPostcompProperty_top_right (W₁ W₂ : MorphismProperty C)
    [IsProperFactorization W₁ W₂] : W₂.HasOfPostcompProperty ⊤ where
  of_postcomp _ _ _ hfg := of_comp_right (W₁ := W₁) hfg

/-- Dualizes a proper factorization system `(W₁, W₂)` on `C` to `(W₂.op, W₁.op)` on `Cᵒᵖ`. -/
@[expose]
instance op {W₁ W₂ : MorphismProperty C} [IsProperFactorization W₁ W₂] :
    IsProperFactorization W₂.op W₁.op where
  le_epimorphisms _ _ f hf := by
    rw [← monomorphisms_op]
    exact le_monomorphisms (W₁ := W₁) f.unop hf
  le_monomorphisms _ _ f hf := by
    rw [← epimorphisms_op]
    exact le_epimorphisms (W₂ := W₂) f.unop hf

/-- Dualizes a proper factorization system `(W₁, W₂)` on `Cᵒᵖ` to `(W₂.unop, W₁.unop)` on `C`. -/
@[expose]
instance unop {W₁ W₂ : MorphismProperty Cᵒᵖ} [IsProperFactorization W₁ W₂] :
    IsProperFactorization W₂.unop W₁.unop where
  le_epimorphisms _ _ f hf := by
    rw [← monomorphisms_unop]
    exact le_monomorphisms (W₁ := W₁) f.op hf
  le_monomorphisms _ _ f hf := by
    rw [← epimorphisms_unop]
    exact le_epimorphisms (W₂ := W₂) f.op hf

/-- If `(epimorphisms C, monomorphisms C)` forms a proper factorization system on `C`, then `C` is
`Balanced`. -/
theorem balanced [h : IsProperFactorization (epimorphisms C) (monomorphisms C)] : Balanced C where
  isIso_of_mono_of_epi f hm he :=
    @IsOrthogonalFactorization.isIso_of_mem_left_of_mem_right _ _
      (epimorphisms C) (monomorphisms C) h.toIsOrthogonalFactorization _ _ f he hm

end IsProperFactorization

/-- `(W₂.op, W₁.op)` is a proper factorization system on `Cᵒᵖ` if and only if `(W₁, W₂)` is a
proper factorization system on `C`. -/
theorem isProperFactorization_op_iff {W₁ W₂ : MorphismProperty C} :
    IsProperFactorization W₂.op W₁.op ↔ IsProperFactorization W₁ W₂ :=
  ⟨fun _ ↦ inferInstanceAs (IsProperFactorization W₁.op.unop W₂.op.unop),
   fun _ ↦ inferInstance⟩

/-- `(W₂.unop, W₁.unop)` is a proper factorization system on `C` if and only if `(W₁, W₂)` is a
proper factorization system on `Cᵒᵖ`. -/
theorem isProperFactorization_unop_iff {W₁ W₂ : MorphismProperty Cᵒᵖ} :
    IsProperFactorization W₂.unop W₁.unop ↔ IsProperFactorization W₁ W₂ :=
  ⟨fun _ ↦ inferInstanceAs (IsProperFactorization W₁.unop.op W₂.unop.op),
   fun _ ↦ inferInstance⟩

/-- The trivial orthogonal factorization system `(isomorphisms C, ⊤)` is proper if and only if
every morphism in `C` is a monomorphism. -/
theorem isProperFactorization_isomorphisms_top_iff :
    IsProperFactorization (isomorphisms C) ⊤ ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Mono f :=
  ⟨fun h _ _ f ↦ h.le_monomorphisms f trivial,
   fun h ↦
     { le_epimorphisms := isomorphisms_le_of_containsIdentities (epimorphisms C)
       le_monomorphisms := fun _ _ f _ ↦ h f }⟩

/-- Whenever every morphism in `C` is a monomorphism (`monomorphisms C = ⊤`),
`(isomorphisms C, monomorphisms C)` forms a proper factorization system on `C`. -/
theorem isProperFactorization_isomorphisms_monomorphisms_of_forall_mono
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Mono f) :
    IsProperFactorization (isomorphisms C) (monomorphisms C) := by
  have htop : monomorphisms C = ⊤ := eq_top_iff.mpr fun _ _ f _ ↦ h f
  rw [htop]
  exact isProperFactorization_isomorphisms_top_iff.mpr h

/-- The dual trivial orthogonal factorization system `(⊤, isomorphisms C)` is proper if and only if
every morphism in `C` is an epimorphism. -/
theorem isProperFactorization_top_isomorphisms_iff :
    IsProperFactorization ⊤ (isomorphisms C) ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Epi f :=
  ⟨fun h _ _ f ↦ h.le_epimorphisms f trivial,
   fun h ↦
     { le_epimorphisms := fun _ _ f _ ↦ h f
       le_monomorphisms := isomorphisms_le_of_containsIdentities (monomorphisms C) }⟩

/-- Whenever every morphism in `C` is an epimorphism (`epimorphisms C = ⊤`),
`(epimorphisms C, isomorphisms C)` forms a proper factorization system on `C`. -/
theorem isProperFactorization_epimorphisms_isomorphisms_of_forall_epi
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Epi f) :
    IsProperFactorization (epimorphisms C) (isomorphisms C) := by
  have htop : epimorphisms C = ⊤ := eq_top_iff.mpr fun _ _ f _ ↦ h f
  rw [htop]
  exact isProperFactorization_top_isomorphisms_iff.mpr h

/-- In any category admitting strong epimorphism–monomorphism factorizations,
`(strongEpimorphisms C, monomorphisms C)` forms a proper factorization system. -/
@[expose]
instance instIsProperFactorizationStrongEpimorphismsMonomorphisms
    [Limits.HasStrongEpiMonoFactorisations C] :
    IsProperFactorization (strongEpimorphisms C) (monomorphisms C) where
  le_epimorphisms := strongEpimorphisms_le_epimorphisms
  le_monomorphisms := le_rfl

/-- Whenever every morphism in `C` factors as an epimorphism followed by a strong monomorphism,
`(epimorphisms C, strongMonomorphisms C)` forms a proper factorization system. -/
@[expose]
instance instIsProperFactorizationEpimorphismsStrongMonomorphisms
    [HasFactorization (epimorphisms C) (strongMonomorphisms C)] :
    IsProperFactorization (epimorphisms C) (strongMonomorphisms C) where
  le_epimorphisms := le_rfl
  le_monomorphisms := strongMonomorphisms_le_monomorphisms

/-- `(strongEpimorphisms C, monomorphisms C)` is a proper factorization system on `C` if and only
if every morphism in `C` factors as a strong epimorphism followed by a monomorphism. -/
theorem isProperFactorization_strongEpimorphisms_monomorphisms_iff :
    IsProperFactorization (strongEpimorphisms C) (monomorphisms C) ↔
      HasFactorization (strongEpimorphisms C) (monomorphisms C) := by
  rw [isProperFactorization_iff, isOrthogonalFactorization_strongEpimorphisms_monomorphisms_iff_fac]
  exact and_iff_left ⟨strongEpimorphisms_le_epimorphisms, le_rfl⟩

/-- `(epimorphisms C, strongMonomorphisms C)` is a proper factorization system on `C` if and only
if every morphism in `C` factors as an epimorphism followed by a strong monomorphism. -/
theorem isProperFactorization_epimorphisms_strongMonomorphisms_iff :
    IsProperFactorization (epimorphisms C) (strongMonomorphisms C) ↔
      HasFactorization (epimorphisms C) (strongMonomorphisms C) := by
  rw [isProperFactorization_iff, isOrthogonalFactorization_epimorphisms_strongMonomorphisms_iff]
  exact and_iff_left ⟨le_rfl, strongMonomorphisms_le_monomorphisms⟩

/-- In any category admitting strong epimorphism–monomorphism factorizations, strong epimorphisms
coincide with extremal epimorphisms. -/
theorem strongEpimorphisms_eq_extremalEpimorphisms [Limits.HasStrongEpiMonoFactorisations C] :
    strongEpimorphisms C = extremalEpimorphisms C :=
  le_antisymm strongEpimorphisms_le_extremalEpimorphisms
    (IsProperFactorization.extremalEpimorphisms_le_left (strongEpimorphisms C) (monomorphisms C))

/-- Whenever every morphism in `C` factors as an epimorphism followed by a strong monomorphism,
strong monomorphisms coincide with extremal monomorphisms. -/
theorem strongMonomorphisms_eq_extremalMonomorphisms
    [HasFactorization (epimorphisms C) (strongMonomorphisms C)] :
    strongMonomorphisms C = extremalMonomorphisms C :=
  le_antisymm strongMonomorphisms_le_extremalMonomorphisms
    (IsProperFactorization.extremalMonomorphisms_le_right
      (epimorphisms C) (strongMonomorphisms C))

/-- In every regular category, `(regularEpi C, monomorphisms C)` forms a proper factorization
system. -/
@[expose]
instance instIsProperFactorizationRegularEpiMonomorphisms [Regular C] :
    IsProperFactorization (regularEpi C) (monomorphisms C) where
  le_epimorphisms := regularEpi_le_epimorphisms
  le_monomorphisms := le_rfl

/-- In a `StrongEpiCategory` admitting strong epimorphism–monomorphism factorizations,
`(epimorphisms C, monomorphisms C)` forms a proper factorization system. -/
@[expose]
instance instIsProperFactorizationEpimorphismsMonomorphisms
    [Limits.HasStrongEpiMonoFactorisations C] [StrongEpiCategory C] :
    IsProperFactorization (epimorphisms C) (monomorphisms C) where
  le_epimorphisms := le_rfl
  le_monomorphisms := le_rfl

/-- For `(epimorphisms C, monomorphisms C)`, properness coincides with orthogonality. -/
theorem isProperFactorization_epimorphisms_monomorphisms_iff_isOrthogonalFactorization :
    IsProperFactorization (epimorphisms C) (monomorphisms C) ↔
      IsOrthogonalFactorization (epimorphisms C) (monomorphisms C) :=
  ⟨fun h ↦ h.toIsOrthogonalFactorization,
   fun h ↦ { toIsOrthogonalFactorization := h, le_epimorphisms := le_rfl,
             le_monomorphisms := le_rfl }⟩

/-- `(epimorphisms C, monomorphisms C)` is a proper factorization system on `C` if and only if `C`
admits strong epimorphism–monomorphism factorizations and is `Balanced`. -/
theorem isProperFactorization_epimorphisms_monomorphisms_iff :
    IsProperFactorization (epimorphisms C) (monomorphisms C) ↔
      Limits.HasStrongEpiMonoFactorisations C ∧ Balanced C := by
  rw [isProperFactorization_epimorphisms_monomorphisms_iff_isOrthogonalFactorization,
    isOrthogonalFactorization_epimorphisms_monomorphisms_iff_balanced]

/-- `(epimorphisms C, monomorphisms C)` is a proper factorization system on `C` if and only if `C`
is a `StrongEpiCategory` and admits `(epimorphisms C, monomorphisms C)` factorizations. -/
theorem isProperFactorization_epimorphisms_monomorphisms_iff_strongEpiCategory :
    IsProperFactorization (epimorphisms C) (monomorphisms C) ↔
      StrongEpiCategory C ∧ HasFactorization (epimorphisms C) (monomorphisms C) := by
  rw [isProperFactorization_epimorphisms_monomorphisms_iff_isOrthogonalFactorization,
    isOrthogonalFactorization_epimorphisms_monomorphisms_iff_fac, and_comm]

/-- In a category with pullbacks, `(epimorphisms C, monomorphisms C)` is a proper factorization
system if and only if `C` is `Balanced` and admits `(epimorphisms C, monomorphisms C)`
factorizations. -/
theorem isProperFactorization_epimorphisms_monomorphisms_iff_of_hasPullbacks
    [Limits.HasPullbacks C] :
    IsProperFactorization (epimorphisms C) (monomorphisms C) ↔
      Balanced C ∧ HasFactorization (epimorphisms C) (monomorphisms C) := by
  rw [isProperFactorization_epimorphisms_monomorphisms_iff_strongEpiCategory]
  refine ⟨fun ⟨hsec, hfac⟩ ↦ ⟨inferInstance, hfac⟩, fun ⟨hbal, hfac⟩ ↦ ⟨?_, hfac⟩⟩
  refine { strongEpi_of_epi := fun {A B} e he ↦ ?_ }
  refine { epi := he, llp := fun {X Y} m hm ↦ ⟨fun {f g} sq ↦ ⟨⟨?_⟩⟩⟩ }
  have : Mono (pullback.fst g m) := pullback.fst_of_mono
  have hu : pullback.lift e f sq.w.symm ≫ pullback.fst g m = e := pullback.lift_fst _ _ _
  have : Epi (pullback.lift e f sq.w.symm ≫ pullback.fst g m) := hu.symm ▸ he
  have : Epi (pullback.fst g m) := epi_of_epi (pullback.lift e f sq.w.symm) (pullback.fst g m)
  have : IsIso (pullback.fst g m) := isIso_of_mono_of_epi (pullback.fst g m)
  exact
    { l := inv (pullback.fst g m) ≫ pullback.snd g m
      fac_left := by rw [← hu, assoc, IsIso.hom_inv_id_assoc, pullback.lift_snd]
      fac_right := by rw [assoc, ← pullback.condition, IsIso.inv_hom_id_assoc] }

/-- Whenever `(epimorphisms C, monomorphisms C)` forms a proper factorization system on `C`,
epimorphisms coincide with strong epimorphisms. -/
theorem epimorphisms_eq_strongEpimorphisms_of_isProperFactorization
    [IsProperFactorization (epimorphisms C) (monomorphisms C)] :
    epimorphisms C = strongEpimorphisms C := by
  have : StrongEpiCategory C :=
    (isProperFactorization_epimorphisms_monomorphisms_iff_strongEpiCategory.mp inferInstance).1
  exact strongEpimorphisms_eq_epimorphisms.symm

/-- Whenever `(epimorphisms C, monomorphisms C)` forms a proper factorization system on `C`,
epimorphisms coincide with extremal epimorphisms. -/
theorem epimorphisms_eq_extremalEpimorphisms_of_isProperFactorization
    [IsProperFactorization (epimorphisms C) (monomorphisms C)] :
    epimorphisms C = extremalEpimorphisms C :=
  le_antisymm
    (epimorphisms_eq_strongEpimorphisms_of_isProperFactorization.le.trans
      strongEpimorphisms_le_extremalEpimorphisms)
    extremalEpimorphisms_le_epimorphisms

/-- Whenever `(epimorphisms C, monomorphisms C)` forms a proper factorization system on `C`,
monomorphisms coincide with strong monomorphisms. -/
theorem monomorphisms_eq_strongMonomorphisms_of_isProperFactorization
    [IsProperFactorization (epimorphisms C) (monomorphisms C)] :
    monomorphisms C = strongMonomorphisms C := by
  have : StrongEpiCategory C :=
    (isProperFactorization_epimorphisms_monomorphisms_iff_strongEpiCategory.mp inferInstance).1
  have : StrongMonoCategory C := StrongEpiCategory.strongMonoCategory
  exact strongMonomorphisms_eq_monomorphisms.symm

/-- Whenever `(epimorphisms C, monomorphisms C)` forms a proper factorization system on `C`,
monomorphisms coincide with extremal monomorphisms. -/
theorem monomorphisms_eq_extremalMonomorphisms_of_isProperFactorization
    [IsProperFactorization (epimorphisms C) (monomorphisms C)] :
    monomorphisms C = extremalMonomorphisms C :=
  le_antisymm
    (monomorphisms_eq_strongMonomorphisms_of_isProperFactorization.le.trans
      strongMonomorphisms_le_extremalMonomorphisms)
    extremalMonomorphisms_le_monomorphisms

/-- Epimorphisms (surjections) and monomorphisms (injections) form a proper factorization system on
`Type u`. -/
@[expose]
instance instIsProperFactorizationEpimorphismsMonomorphismsType :
    IsProperFactorization (epimorphisms (Type u)) (monomorphisms (Type u)) where
  le_epimorphisms := le_rfl
  le_monomorphisms := le_rfl

end ProperFactorizationSystems

section QuotientPosetAndWellFoundedness

variable {C : Type u} [Category.{v} C]

/-- Type of `W₁`-quotient representatives out of `X : C`, wrapping `{ d : Under X // W₁ d.hom }`
with the coslice coarsening preorder where the identity `𝟙 X` is largest. -/
@[ext]
structure WQuotientRep (W₁ : MorphismProperty C) (X : C) : Type (max u v) where
  /-- Underlying coslice object in `Under X`. -/
  val : Under X
  /-- Witness that `val.hom` belongs to `W₁`. -/
  property : W₁ val.hom

namespace WQuotientRep

/-- Equivalence between `WQuotientRep W₁ X` and the subtype `{ d : Under X // W₁ d.hom }`. -/
@[expose, simps]
def equivSubtype (W₁ : MorphismProperty C) (X : C) :
    WQuotientRep W₁ X ≃ { d : Under X // W₁ d.hom } where
  toFun d := ⟨d.1, d.2⟩
  invFun d := ⟨d.1, d.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Preorder on `WQuotientRep W₁ X` defined by `d' ≤ d ↔ ∃ h, d.1.hom ≫ h = d'.1.hom`, so that
coarser quotients are smaller and `𝟙 X` is largest. -/
instance instPreorder (W₁ : MorphismProperty C) (X : C) : Preorder (WQuotientRep W₁ X) where
  le d' d := ∃ h : d.1.right ⟶ d'.1.right, d.1.hom ≫ h = d'.1.hom
  le_refl d := ⟨𝟙 d.1.right, comp_id d.1.hom⟩
  le_trans _ _ _ := fun ⟨h₂₁, hh₂₁⟩ ⟨h₃₂, hh₃₂⟩ ↦ ⟨h₃₂ ≫ h₂₁, by rw [← assoc, hh₃₂, hh₂₁]⟩

/-- Characterization of `≤` in `WQuotientRep W₁ X`. -/
@[grind =]
theorem le_iff {W₁ : MorphismProperty C} {X : C} (d' d : WQuotientRep W₁ X) :
    d' ≤ d ↔ ∃ h : d.1.right ⟶ d'.1.right, d.1.hom ≫ h = d'.1.hom := Iff.rfl

end WQuotientRep

/-- Poset of `W₁`-quotients of `X : C`, defined as the antisymmetrization of `WQuotientRep W₁ X`
under mutual coslice factorization. -/
@[expose]
def QuotientPoset (W₁ : MorphismProperty C) (X : C) : Type (max u v) :=
  Antisymmetrization (WQuotientRep W₁ X) (· ≤ ·)

/-- Definitional unfolding of `MorphismProperty.QuotientPoset`. -/
lemma quotientPoset_def (W₁ : MorphismProperty C) (X : C) :
    QuotientPoset W₁ X = Antisymmetrization (WQuotientRep W₁ X) (· ≤ ·) := rfl

namespace QuotientPoset

/-- Partial order on `QuotientPoset W₁ X` induced by `Antisymmetrization`. -/
instance instPartialOrder (W₁ : MorphismProperty C) (X : C) :
    PartialOrder (QuotientPoset W₁ X) :=
  inferInstanceAs (PartialOrder (Antisymmetrization (WQuotientRep W₁ X) (· ≤ ·)))

/-- Equivalence class in `QuotientPoset W₁ X` of a morphism `q : X ⟶ Q` satisfying `W₁ q`. -/
@[expose]
def mk {W₁ : MorphismProperty C} {X Q : C} (q : X ⟶ Q) (hq : W₁ q) : QuotientPoset W₁ X :=
  toAntisymmetrization (· ≤ ·) (⟨Under.mk q, hq⟩ : WQuotientRep W₁ X)

/-- Definitional unfolding of `QuotientPoset.mk`. -/
lemma mk_def {W₁ : MorphismProperty C} {X Q : C} (q : X ⟶ Q) (hq : W₁ q) :
    mk q hq = toAntisymmetrization (· ≤ ·) (⟨Under.mk q, hq⟩ : WQuotientRep W₁ X) := rfl

/-- Induction principle for predicates on `QuotientPoset W₁ X`. -/
@[elab_as_elim]
theorem ind {W₁ : MorphismProperty C} {X : C} {motive : QuotientPoset W₁ X → Prop}
    (h : ∀ ⦃Q : C⦄ (q : X ⟶ Q) (hq : W₁ q), motive (mk q hq))
    (x : QuotientPoset W₁ X) : motive x :=
  Antisymmetrization.ind (· ≤ ·) (fun r ↦ by
    have hr : mk r.1.hom r.2 = toAntisymmetrization (· ≤ ·) r :=
      Quotient.sound ⟨⟨𝟙 r.1.right, comp_id _⟩, ⟨𝟙 r.1.right, comp_id _⟩⟩
    exact hr ▸ h r.1.hom r.2) x

/-- Binary induction principle for predicates on `QuotientPoset W₁ X`. -/
@[elab_as_elim]
theorem ind₂ {W₁ : MorphismProperty C} {X : C}
    {motive : QuotientPoset W₁ X → QuotientPoset W₁ X → Prop}
    (h : ∀ ⦃Q₁ Q₂ : C⦄ (q₁ : X ⟶ Q₁) (hq₁ : W₁ q₁) (q₂ : X ⟶ Q₂) (hq₂ : W₁ q₂),
      motive (mk q₁ hq₁) (mk q₂ hq₂))
    (x y : QuotientPoset W₁ X) : motive x y :=
  ind (fun _ q₁ hq₁ ↦ ind (fun _ q₂ hq₂ ↦ h q₁ hq₁ q₂ hq₂) y) x

/-- In `QuotientPoset W₁ X`, `mk q' hq' ≤ mk q hq` holds if and only if `q'` factors through `q` via
some morphism `h : Q ⟶ Q'` with `q ≫ h = q'`. -/
@[grind =]
theorem mk_le_mk_iff {W₁ : MorphismProperty C} {X Q Q' : C} {q : X ⟶ Q} {q' : X ⟶ Q'}
    {hq : W₁ q} {hq' : W₁ q'} :
    mk q' hq' ≤ mk q hq ↔ ∃ h : Q ⟶ Q', q ≫ h = q' := Iff.rfl

/-- When `W₁ ≤ epimorphisms C`, two `W₁`-quotients `q : X ⟶ Q` and `q' : X ⟶ Q'` represent the
same element of `QuotientPoset W₁ X` if and only if there is an isomorphism `e : Q ≅ Q'` with
`q ≫ e.hom = q'`. -/
theorem mk_eq_mk_iff_of_le_epimorphisms {W₁ : MorphismProperty C} (hW₁ : W₁ ≤ epimorphisms C)
    {X Q Q' : C} {q : X ⟶ Q} {hq : W₁ q} {q' : X ⟶ Q'} {hq' : W₁ q'} :
    mk q hq = mk q' hq' ↔ ∃ e : Q ≅ Q', q ≫ e.hom = q' := by
  rw [le_antisymm_iff, mk_le_mk_iff, mk_le_mk_iff]
  refine ⟨fun ⟨⟨h₂, hh₂⟩, ⟨h₁, hh₁⟩⟩ ↦ ?_,
    fun ⟨e, he⟩ ↦ ⟨⟨e.inv, by rw [← he, assoc, e.hom_inv_id, comp_id]⟩, ⟨e.hom, he⟩⟩⟩
  have : Epi q := hW₁ q hq
  have : Epi q' := hW₁ q' hq'
  exact ⟨⟨h₁, h₂,
    (cancel_epi q).mp (by rw [← assoc, hh₁, hh₂, comp_id]),
    (cancel_epi q').mp (by rw [← assoc, hh₂, hh₁, comp_id])⟩, hh₁⟩

/-- In any proper factorization system `(W₁, W₂)`, `mk q hq = mk q' hq'` holds if and only if there
is an isomorphism `e : Q ≅ Q'` commuting with `q` and `q'`. -/
theorem mk_eq_mk_iff {W₁ W₂ : MorphismProperty C} [IsProperFactorization W₁ W₂]
    {X Q Q' : C} {q : X ⟶ Q} {hq : W₁ q} {q' : X ⟶ Q'} {hq' : W₁ q'} :
    mk q hq = mk q' hq' ↔ ∃ e : Q ≅ Q', q ≫ e.hom = q' :=
  mk_eq_mk_iff_of_le_epimorphisms (IsProperFactorization.le_epimorphisms (W₂ := W₂))

/-- When `W₁` contains identities, `QuotientPoset W₁ X` has top element `mk (𝟙 X) (W₁.id_mem X)`. -/
instance instOrderTop {W₁ : MorphismProperty C} [W₁.ContainsIdentities] (X : C) :
    OrderTop (QuotientPoset W₁ X) where
  top := mk (𝟙 X) (W₁.id_mem X)
  le_top := ind fun _ q _ ↦ mk_le_mk_iff.mpr ⟨q, id_comp q⟩

/-- Definitional unfolding of `⊤` in `QuotientPoset W₁ X`. -/
lemma top_def {W₁ : MorphismProperty C} [W₁.ContainsIdentities] (X : C) :
    (⊤ : QuotientPoset W₁ X) = mk (𝟙 X) (W₁.id_mem X) := rfl

/-- The identity morphism `𝟙 X` represents the top element `⊤` of `QuotientPoset W₁ X`. -/
@[simp, grind =]
theorem mk_id {W₁ : MorphismProperty C} [W₁.ContainsIdentities] {X : C} (h : W₁ (𝟙 X)) :
    mk (𝟙 X) h = ⊤ := rfl

/-- When `W₁` contains identities and `W₁ ≤ epimorphisms C`, a `W₁`-quotient `q : X ⟶ Q` equals
`⊤` in `QuotientPoset W₁ X` if and only if `q` is an isomorphism. -/
theorem mk_eq_top_iff_of_le_epimorphisms {W₁ : MorphismProperty C} [W₁.ContainsIdentities]
    (hW₁ : W₁ ≤ epimorphisms C) {X Q : C} {q : X ⟶ Q} {hq : W₁ q} :
    mk q hq = ⊤ ↔ IsIso q := by
  rw [top_def, mk_eq_mk_iff_of_le_epimorphisms hW₁]
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun _ ↦ ⟨(asIso q).symm, IsIso.hom_inv_id q⟩⟩
  have hq_eq : q = e.inv := by rw [← id_comp e.inv, ← he, assoc, e.hom_inv_id, comp_id]
  rw [hq_eq]
  infer_instance

/-- When `W₁` contains identities and `W₁ ≤ epimorphisms C`, a `W₁`-quotient `q : X ⟶ Q` is
strictly smaller than `⊤` in `QuotientPoset W₁ X` if and only if `q` is not an isomorphism. -/
theorem mk_lt_top_iff_of_le_epimorphisms {W₁ : MorphismProperty C} [W₁.ContainsIdentities]
    (hW₁ : W₁ ≤ epimorphisms C) {X Q : C} {q : X ⟶ Q} {hq : W₁ q} :
    mk q hq < ⊤ ↔ ¬ IsIso q := by
  rw [lt_top_iff_ne_top, not_iff_not, mk_eq_top_iff_of_le_epimorphisms hW₁]

/-- Order embedding `QuotientPoset W₁ X ↪o QuotientPoset W₁' X` induced by an inclusion
`W₁ ≤ W₁'`. -/
@[expose]
def orderEmbeddingOfLE {W₁ W₁' : MorphismProperty C} (h : W₁ ≤ W₁') (X : C) :
    QuotientPoset W₁ X ↪o QuotientPoset W₁' X where
  toFun := Quotient.lift
    (fun r : WQuotientRep W₁ X ↦
      toAntisymmetrization (· ≤ ·) (⟨r.1, h r.1.hom r.2⟩ : WQuotientRep W₁' X))
    fun _ _ ⟨h₁, h₂⟩ ↦ Quotient.sound ⟨h₁, h₂⟩
  inj' a b heq := by
    induction a using ind with | _ q₁ hq₁ =>
    induction b using ind with | _ q₂ hq₂ =>
    exact le_antisymm (mk_le_mk_iff.mp heq.le) (mk_le_mk_iff.mp heq.ge)
  map_rel_iff' {a b} := by
    induction a using ind with | _ q₁ hq₁ =>
    induction b using ind with | _ q₂ hq₂ =>
    exact Iff.rfl

/-- `orderEmbeddingOfLE` maps `mk q hq` to `mk q (h q hq)`. -/
@[simp, grind =]
theorem orderEmbeddingOfLE_mk {W₁ W₁' : MorphismProperty C} (h : W₁ ≤ W₁') {X Q : C}
    (q : X ⟶ Q) (hq : W₁ q) :
    orderEmbeddingOfLE h X (mk q hq) = mk q (h q hq) := rfl

/-- Every isomorphism out of `X` represents the same quotient class as `𝟙 X`, so
`QuotientPoset (isomorphisms C) X` is a subsingleton. -/
@[expose]
instance instSubsingletonIsomorphisms (X : C) :
    Subsingleton (QuotientPoset (isomorphisms C) X) :=
  ⟨ind fun _ q (_ : IsIso q) ↦ ind fun _ q' (_ : IsIso q') ↦
    le_antisymm (mk_le_mk_iff.mpr ⟨inv q' ≫ q, IsIso.hom_inv_id_assoc q' q⟩)
      (mk_le_mk_iff.mpr ⟨inv q ≫ q', IsIso.hom_inv_id_assoc q q'⟩)⟩

end QuotientPoset

/-- A morphism property `W₁` on `C` is quotient-well-founded (`W₁`-well-founded in the sense of
Reggio) if for every object `X : C`, the strict coarsening relation `<` on `QuotientPoset W₁ X` is
well-founded. -/
class IsQuotientWellFounded (W₁ : MorphismProperty C) : Prop where
  /-- Well-foundedness of `<` on `QuotientPoset W₁ X` for every object `X : C`. -/
  wellFoundedLT : ∀ X : C, WellFoundedLT (QuotientPoset W₁ X) := by infer_instance

attribute [instance] IsQuotientWellFounded.wellFoundedLT

/-- Definitional characterization of `IsQuotientWellFounded W₁`. -/
@[grind =]
theorem isQuotientWellFounded_iff (W₁ : MorphismProperty C) :
    IsQuotientWellFounded W₁ ↔ ∀ X : C, WellFoundedLT (QuotientPoset W₁ X) :=
  ⟨fun h ↦ h.wellFoundedLT, fun h ↦ { wellFoundedLT := h }⟩

/-- If every object `X : C` has only finitely many `W₁`-quotient classes, then `W₁` is
quotient-well-founded. -/
theorem IsQuotientWellFounded.of_finite {W₁ : MorphismProperty C}
    (h : ∀ X : C, Finite (QuotientPoset W₁ X)) : IsQuotientWellFounded W₁ where
  wellFoundedLT X :=
    have := h X
    Finite.to_wellFoundedLT

/-- Quotient well-foundedness transfers downward along inclusions `W₁ ≤ W₁'`. -/
theorem IsQuotientWellFounded.of_le {W₁ W₁' : MorphismProperty C} (h : W₁ ≤ W₁')
    [IsQuotientWellFounded W₁'] : IsQuotientWellFounded W₁ where
  wellFoundedLT X := (QuotientPoset.orderEmbeddingOfLE h X).wellFoundedLT

/-- The class `isomorphisms C` is unconditionally quotient-well-founded on every category `C`. -/
@[expose]
instance instIsQuotientWellFoundedIsomorphisms : IsQuotientWellFounded (isomorphisms C) :=
  IsQuotientWellFounded.of_finite fun _ ↦ inferInstance

end QuotientPosetAndWellFoundedness

section SeparationWitnesses

/-- On `Type u`, `(isomorphisms (Type u), ⊤)` is not a proper factorization system because not every
function is injective. -/
theorem not_isProperFactorization_isomorphisms_top_type :
    ¬ IsProperFactorization (isomorphisms (Type u)) ⊤ := fun h ↦
  monomorphisms_type_ne_top
    (eq_top_iff.mpr fun _ _ f _ ↦ isProperFactorization_isomorphisms_top_iff.mp h f)

/-- On `Type u`, `(⊤, isomorphisms (Type u))` is not a proper factorization system because not every
function is surjective. -/
theorem not_isProperFactorization_top_isomorphisms_type :
    ¬ IsProperFactorization ⊤ (isomorphisms (Type u)) := fun h ↦
  epimorphisms_type_ne_top
    (eq_top_iff.mpr fun _ _ f _ ↦ isProperFactorization_top_isomorphisms_iff.mp h f)

/-- Non-vacuity and non-triviality witness on `Type u`: `(epimorphisms (Type u),
monomorphisms (Type u))` is a proper factorization system strictly distinct from both
`(isomorphisms (Type u), ⊤)` and `(⊤, isomorphisms (Type u))`. -/
theorem exists_nontrivial_isProperFactorization_type :
    ∃ W₁ W₂ : MorphismProperty (Type u),
      IsProperFactorization W₁ W₂ ∧
        W₁ ≠ isomorphisms (Type u) ∧ W₂ ≠ ⊤ ∧
        W₁ ≠ ⊤ ∧ W₂ ≠ isomorphisms (Type u) :=
  ⟨epimorphisms (Type u), monomorphisms (Type u), inferInstance,
    epimorphisms_type_ne_isomorphisms, monomorphisms_type_ne_top,
    epimorphisms_type_ne_top, monomorphisms_type_ne_isomorphisms⟩

private def predHomNat (n : ℕ) : (ℕ : Type) ⟶ (ℕ : Type) :=
  TypeCat.ofHom fun k ↦ k - n

private lemma epi_predHomNat (n : ℕ) : epimorphisms Type (predHomNat n) :=
  (epi_iff_surjective _).mpr fun m ↦ ⟨m + n, Nat.add_sub_cancel m n⟩

/-- Even though `(epimorphisms Type, monomorphisms Type)` is a proper factorization system on
`Type`, `epimorphisms Type` is not quotient-well-founded: `n ↦ (· - n)` yields an infinite strictly
descending chain in `QuotientPoset (epimorphisms Type) ℕ`. -/
theorem not_isQuotientWellFounded_epimorphisms_type :
    ¬ IsQuotientWellFounded (epimorphisms Type) := fun hwf ↦ by
  let wf : WellFounded (· < · : QuotientPoset (epimorphisms Type) (ℕ : Type) → _ → Prop) :=
    hwf.wellFoundedLT (ℕ : Type)
  let seq : ℕ → QuotientPoset (epimorphisms Type) (ℕ : Type) :=
    fun n ↦ QuotientPoset.mk (predHomNat n) (epi_predHomNat n)
  have hlt : ∀ n : ℕ, seq (n + 1) < seq n := fun n ↦ by
    rw [lt_iff_le_not_ge, QuotientPoset.mk_le_mk_iff, QuotientPoset.mk_le_mk_iff]
    refine ⟨⟨predHomNat 1, ?_⟩, ?_⟩
    · ext k
      exact (Nat.sub_sub k n 1).symm
    · rintro ⟨g, hg⟩
      have h0 : g ((predHomNat (n + 1)) 0) = (predHomNat n) 0 :=
        congrArg (fun k : (ℕ : Type) ⟶ (ℕ : Type) ↦ k 0) hg
      have h1 : g ((predHomNat (n + 1)) (n + 1)) = (predHomNat n) (n + 1) :=
        congrArg (fun k : (ℕ : Type) ⟶ (ℕ : Type) ↦ k (n + 1)) hg
      change g (0 - (n + 1)) = 0 - n at h0
      change g ((n + 1) - (n + 1)) = (n + 1) - n at h1
      rw [Nat.zero_sub, Nat.zero_sub] at h0
      rw [Nat.sub_self, Nat.add_sub_cancel_left] at h1
      exact absurd (h0.symm.trans h1) (by decide)
  obtain ⟨_, ⟨m, rfl⟩, hmin⟩ := wf.has_min (Set.range seq) ⟨seq 0, 0, rfl⟩
  exact hmin (seq (m + 1)) ⟨m + 1, rfl⟩ (hlt m)

section ThinCategory

variable {C : Type u} [Category.{v} C]

/-- In a thin category, every morphism is a monomorphism (`monomorphisms C = ⊤`). -/
theorem monomorphisms_eq_top_of_isThin [Quiver.IsThin C] : monomorphisms C = ⊤ :=
  eq_top_iff.mpr fun _ _ f _ ↦ monomorphisms.infer_property f

/-- In a thin category, every morphism is an epimorphism (`epimorphisms C = ⊤`). -/
theorem epimorphisms_eq_top_of_isThin [Quiver.IsThin C] : epimorphisms C = ⊤ :=
  eq_top_iff.mpr fun _ _ f _ ↦ epimorphisms.infer_property f

/-- Every thin category admits `(isomorphisms C, monomorphisms C)` as a proper factorization
system. -/
theorem isProperFactorization_isomorphisms_monomorphisms_of_isThin [Quiver.IsThin C] :
    IsProperFactorization (isomorphisms C) (monomorphisms C) :=
  isProperFactorization_isomorphisms_monomorphisms_of_forall_mono fun _ _ _ ↦ inferInstance

/-- Every thin category admits `(epimorphisms C, isomorphisms C)` as a proper factorization
system. -/
theorem isProperFactorization_epimorphisms_isomorphisms_of_isThin [Quiver.IsThin C] :
    IsProperFactorization (epimorphisms C) (isomorphisms C) :=
  isProperFactorization_epimorphisms_isomorphisms_of_forall_epi fun _ _ _ ↦ inferInstance

/-- Any thin category possessing a non-isomorphic morphism `f : X ⟶ Y` fails to be `Balanced`,
since `f` is automatically both an epimorphism and a monomorphism. -/
theorem not_balanced_of_isThin_of_not_isIso [Quiver.IsThin C] {X Y : C} (f : X ⟶ Y)
    (hf : ¬ IsIso f) : ¬ Balanced C := fun _ ↦
  hf (isIso_of_mono_of_epi f)

/-- In any thin category possessing a non-isomorphic morphism `f : X ⟶ Y`,
`(epimorphisms C, monomorphisms C)` fails to be a proper factorization system. -/
theorem not_isProperFactorization_epimorphisms_monomorphisms_of_isThin_of_not_isIso
    [Quiver.IsThin C] {X Y : C} (f : X ⟶ Y) (hf : ¬ IsIso f) :
    ¬ IsProperFactorization (epimorphisms C) (monomorphisms C) := fun _ ↦
  not_balanced_of_isThin_of_not_isIso f hf IsProperFactorization.balanced

end ThinCategory

/-- On the thin walking-arrow category `Fin 2`, `(isomorphisms (Fin 2), monomorphisms (Fin 2))`
forms a proper factorization system. -/
theorem isProperFactorization_isomorphisms_monomorphisms_fin2 :
    IsProperFactorization (isomorphisms (Fin 2)) (monomorphisms (Fin 2)) :=
  isProperFactorization_isomorphisms_monomorphisms_of_isThin

/-- On `Fin 2`, `isomorphisms (Fin 2)` is quotient-well-founded. -/
theorem isQuotientWellFounded_isomorphisms_fin2 :
    IsQuotientWellFounded (isomorphisms (Fin 2)) :=
  inferInstance

/-- The walking-arrow category `Fin 2` is not `Balanced`, as the unique morphism `0 ⟶ 1` is both an
epimorphism and a monomorphism without being an isomorphism. -/
theorem not_balanced_fin2 : ¬ Balanced (Fin 2) := fun _ ↦ by
  obtain ⟨_, _, f, _, _, hnotiso, _, _⟩ := exists_epi_and_mono_not_isIso_fin2
  exact hnotiso (isIso_of_mono_of_epi f)

/-- On `Fin 2`, `(epimorphisms (Fin 2), monomorphisms (Fin 2))` fails to be a proper factorization
system. -/
theorem not_isProperFactorization_epimorphisms_monomorphisms_fin2 :
    ¬ IsProperFactorization (epimorphisms (Fin 2)) (monomorphisms (Fin 2)) := fun h ↦
  not_isOrthogonalFactorization_epimorphisms_monomorphisms_fin2 h.toIsOrthogonalFactorization

/-- Combined separation witness on `Fin 2`: `Fin 2` admits the quotient-well-founded proper
factorization system `(isomorphisms (Fin 2), monomorphisms (Fin 2))` despite not being `Balanced`
and not admitting `(epimorphisms (Fin 2), monomorphisms (Fin 2))` as a proper factorization
system. -/
theorem fin2_properFactorization_separation :
    IsProperFactorization (isomorphisms (Fin 2)) (monomorphisms (Fin 2)) ∧
      IsQuotientWellFounded (isomorphisms (Fin 2)) ∧
      ¬ Balanced (Fin 2) ∧
      ¬ IsProperFactorization (epimorphisms (Fin 2)) (monomorphisms (Fin 2)) :=
  ⟨isProperFactorization_isomorphisms_monomorphisms_fin2,
    isQuotientWellFounded_isomorphisms_fin2,
    not_balanced_fin2,
    not_isProperFactorization_epimorphisms_monomorphisms_fin2⟩

end SeparationWitnesses

end MorphismProperty

end PaperLib.CategoryTheory
