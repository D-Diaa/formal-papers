module

public import Mathlib.CategoryTheory.Balanced
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.Order.Atoms
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Quotient Objects, Pushouts of Epimorphisms, and Categorical Coimages

This module develops the dual poset of quotient objects of an object in an arbitrary category,
the Hom-range intersection property and greatest lower bounds for binary and wide pushouts of
epimorphisms, and the general theory of categorical coimages (`EpiFactorisation`, `IsCoimage`,
`HasCoimage`, `HasCoimages`).

## Main definitions

- `PaperLib.CategoryTheory.EpiUnder`, `PaperLib.CategoryTheory.QuotientObject`: epimorphic
  coslice objects under `X : C` and the partial order (with top element
  `⊤ = QuotientObject.mk (𝟙 X)`) of isomorphism classes of epimorphisms out of `X`, ordered by
  factorization (`[q'] ≤ [q]` iff `q'` factors through `q`), together with chosen representatives
  `QuotientObject.obj`, `QuotientObject.arrow`, `QuotientObject.underlyingIso`,
  `QuotientObject.ofLE`, and the order isomorphism `QuotientObject.orderIsoSubobjectOp`
  identifying `QuotientObject X ≃o Subobject (Opposite.op X)`.
- `PaperLib.CategoryTheory.Limits.EpiFactorisation`,
  `PaperLib.CategoryTheory.Limits.IsCoimage`,
  `PaperLib.CategoryTheory.Limits.CoimageFactorisation`,
  `PaperLib.CategoryTheory.Limits.HasCoimage`,
  `PaperLib.CategoryTheory.Limits.HasCoimages`,
  `PaperLib.CategoryTheory.Limits.coimage`,
  `PaperLib.CategoryTheory.Limits.coimage.π`,
  `PaperLib.CategoryTheory.Limits.coimage.ι`,
  `PaperLib.CategoryTheory.Limits.coimage.lift`,
  `PaperLib.CategoryTheory.Limits.coimageQuotientObject`: categorical coimages and their
  universal property, together with explicit constructions in `Type u`
  (`PaperLib.CategoryTheory.Limits.Types.epiFactorisation`,
  `PaperLib.CategoryTheory.Limits.Types.isCoimage`).

## Main results

- `PaperLib.CategoryTheory.QuotientObject.isCoatom_iff`,
  `PaperLib.CategoryTheory.QuotientObject.mk_eq_top_iff`,
  `PaperLib.CategoryTheory.QuotientObject.mk_lt_top_iff`: characterization of top, proper, and
  maximal proper quotient objects.
- `PaperLib.CategoryTheory.IsPushout.epi_inl`, `PaperLib.CategoryTheory.IsPushout.epi_inr`,
  `PaperLib.CategoryTheory.IsPushout.epi_comp_inl`,
  `PaperLib.CategoryTheory.IsPushout.epi_comp_inr`,
  `PaperLib.CategoryTheory.IsPushout.isGLB_quotientObject`,
  `PaperLib.CategoryTheory.IsPushout.range_comp_eq_inter`,
  `PaperLib.CategoryTheory.natCard_range_epi_comp`: preservation of epimorphisms under pushouts,
  greatest lower bounds in `QuotientObject X`, Yoneda Hom-range intersection, and Hom-range
  cardinality invariance along epimorphisms.
- `PaperLib.CategoryTheory.Limits.hasWidePushout_of_isEmpty`,
  `PaperLib.CategoryTheory.Limits.isIso_widePushout_head_of_isEmpty`,
  `PaperLib.CategoryTheory.Limits.hasWidePushout_of_unique`,
  `PaperLib.CategoryTheory.Limits.epi_widePushout_head`,
  `PaperLib.CategoryTheory.Limits.epi_widePushout_ι`,
  `PaperLib.CategoryTheory.Limits.isGLB_quotientObject_widePushout_head`,
  `PaperLib.CategoryTheory.Limits.range_widePushout_head_comp`,
  `PaperLib.CategoryTheory.Limits.hasWidePushout_fin_of_hasPushout_epi`: wide pushouts over empty
  and singleton index types, epimorphic stability of head morphisms and legs (as scoped
  instances), greatest lower bounds in `QuotientObject X`, Hom-range intersection for wide
  pushouts, and inductive construction of finite wide pushouts of epimorphisms from binary
  pushouts of epimorphisms.
- `PaperLib.CategoryTheory.Limits.hasCoimage_iff_hasImage_op`,
  `PaperLib.CategoryTheory.Limits.hasCoimages_iff_hasImages_op`: opposite-category duality
  between categorical coimages and categorical images.
- `PaperLib.CategoryTheory.Limits.forall_isIso_coimage_π_imp_mono_iff_forall_mono_coimage_ι`,
  `PaperLib.CategoryTheory.Limits.forall_mono_imp_isIso_coimage_π_iff_balanced`,
  `PaperLib.CategoryTheory.Limits.mono_iff_isIso_coimage_π_of_balanced`,
  `PaperLib.CategoryTheory.Limits.not_mono_iff_exists_not_isIso_epi_factors_of_balanced`,
  `PaperLib.CategoryTheory.Limits.not_isIso_coimage_π_of_not_mono`,
  `PaperLib.CategoryTheory.Limits.not_mono_of_not_isIso_epi_factors`,
  `PaperLib.CategoryTheory.Limits.Types.instHasCoimages`,
  `PaperLib.CategoryTheory.Limits.Types.mono_iff_isIso_coimage_π`,
  `PaperLib.CategoryTheory.Limits.instHasCoimagesFinTwo`,
  `PaperLib.CategoryTheory.Limits.mono_coimage_ι_fin_two`,
  `PaperLib.CategoryTheory.Limits.exists_mono_and_not_isIso_coimage_π_fin_two`: characterization
  of monomorphic coimage inclusions via `IsIso (coimage.π f) → Mono f`, equivalence of the
  converse `Mono f → IsIso (coimage.π f)` with `Balanced C`, balanced-category monomorphism and
  proper-quotient factorization equivalences, and separating benchmark witnesses on `Type u` and
  `Fin 2`.

## References

- F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*, Encyclopedia
  of Mathematics and its Applications 50, Cambridge University Press, 1994, ISBN 0-521-44178-1,
  DOI `10.1017/cbo9780511525858`.
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in
  Mathematics 5, Springer-Verlag, 1998, ISBN 978-0-387-98403-2,
  DOI `10.1007/978-1-4757-4721-8`.
- J. Adámek, H. Herrlich, and G. E. Strecker, *Abstract and Concrete Categories: The Joy of
  Cats*, John Wiley & Sons, 1990, ISBN 0-471-60922-6.
- P. J. Freyd and G. M. Kelly, *Categories of continuous functors, I*, Journal of Pure and
  Applied Algebra 2(3) (1972), 169–191, DOI `10.1016/0022-4049(72)90001-1`.
- E. Riehl, *Category Theory in Context*, Dover Publications, 2017, ISBN 048680903X.
-/

public section

universe w v u

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits Opposite

namespace PaperLib.CategoryTheory

/-! ### 1. Epimorphic Coslices and Quotient Objects -/

section QuotientObject

variable {C : Type u} [Category.{v} C]

/-- An epimorphic coslice object under `X : C`, consisting of a codomain object `right : C` and an
epimorphism `hom : X ⟶ right`. -/
structure EpiUnder (X : C) : Type (max u v) where
  /-- The target object of the epimorphism out of `X`. -/
  right : C
  /-- The structure epimorphism `X ⟶ right`. -/
  hom : X ⟶ right
  /-- Witness that `hom` is an epimorphism. -/
  [epi_hom : Epi hom]

attribute [instance] EpiUnder.epi_hom

namespace EpiUnder

/-- Preorder on `EpiUnder X` defined by `d' ≤ d` iff `d'.hom` factors through `d.hom`
(`∃ h : d.right ⟶ d'.right, d.hom ≫ h = d'.hom`). -/
instance instPreorder (X : C) : Preorder (EpiUnder X) where
  le d' d := ∃ h : d.right ⟶ d'.right, d.hom ≫ h = d'.hom
  le_refl d := ⟨𝟙 d.right, Category.comp_id d.hom⟩
  le_trans _ _ _ := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₂ ≫ h₁, by rw [← Category.assoc, hh₂, hh₁]⟩

/-- Definitional unfolding of the factorization preorder on `EpiUnder X`. -/
lemma le_def {X : C} (d' d : EpiUnder X) :
    (d' ≤ d) = (∃ h : d.right ⟶ d'.right, d.hom ≫ h = d'.hom) := rfl

/-- An epimorphic coslice `d'` is at most `d` if and only if `d'.hom` factors through `d.hom`. -/
@[grind =]
theorem le_iff {X : C} (d' d : EpiUnder X) :
    d' ≤ d ↔ ∃ h : d.right ⟶ d'.right, d.hom ≫ h = d'.hom := Iff.rfl

/-- Top element of `EpiUnder X`, given by the identity epimorphism `𝟙 X : X ⟶ X`. -/
instance instOrderTop (X : C) : OrderTop (EpiUnder X) where
  top := ⟨X, 𝟙 X⟩
  le_top d := ⟨d.hom, Category.id_comp d.hom⟩

/-- `EpiUnder X` is inhabited by `⊤ = ⟨X, 𝟙 X⟩`. -/
instance instInhabited (X : C) : Inhabited (EpiUnder X) := ⟨⊤⟩

/-- The codomain of `⊤ : EpiUnder X` is `X`. -/
@[simp] theorem top_right (X : C) : (⊤ : EpiUnder X).right = X := rfl

/-- The underlying morphism of `⊤ : EpiUnder X` is `𝟙 X`. -/
@[simp] theorem top_hom (X : C) : (⊤ : EpiUnder X).hom = 𝟙 X := rfl

/-- Two epimorphisms out of `X` are mutually factorizable if and only if they are isomorphic under
`X`. -/
theorem antisymmRel_iff_exists_iso {X : C} (d d' : EpiUnder X) :
    AntisymmRel (· ≤ ·) d d' ↔ ∃ e : d.right ≅ d'.right, d.hom ≫ e.hom = d'.hom := by
  constructor
  · rintro ⟨⟨h₂, hh₂⟩, ⟨h₁, hh₁⟩⟩
    refine ⟨{ hom := h₁, inv := h₂, hom_inv_id := ?_, inv_hom_id := ?_ }, hh₁⟩
    · exact (cancel_epi d.hom).mp (by rw [← Category.assoc, hh₁, hh₂, Category.comp_id])
    · exact (cancel_epi d'.hom).mp (by rw [← Category.assoc, hh₂, hh₁, Category.comp_id])
  · rintro ⟨e, he⟩
    exact ⟨⟨e.inv, by rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]⟩, ⟨e.hom, he⟩⟩

end EpiUnder

/-- The poset of quotient objects of `X : C`, defined as isomorphism classes of epimorphisms out of
`X` ordered by factorization (`[q'] ≤ [q]` iff `q'` factors through `q`). -/
@[expose]
def QuotientObject (X : C) : Type (max u v) :=
  Antisymmetrization (EpiUnder X) (· ≤ ·)

/-- Definitional unfolding of `QuotientObject X` as the antisymmetrization of `EpiUnder X`. -/
lemma quotientObject_def (X : C) :
    QuotientObject X = Antisymmetrization (EpiUnder X) (· ≤ ·) := rfl

namespace QuotientObject

/-- Partial order on `QuotientObject X` induced by factorization of epimorphisms out of `X`. -/
instance instPartialOrder (X : C) : PartialOrder (QuotientObject X) :=
  inferInstanceAs (PartialOrder (Antisymmetrization (EpiUnder X) (· ≤ ·)))

/-- Constructs the quotient object of `X` represented by an epimorphism `q : X ⟶ Q`. -/
@[expose]
def mk {X Q : C} (q : X ⟶ Q) [Epi q] : QuotientObject X :=
  toAntisymmetrization (· ≤ ·) ⟨Q, q⟩

/-- Definitional unfolding of `QuotientObject.mk`. -/
lemma mk_def {X Q : C} (q : X ⟶ Q) [Epi q] :
    mk q = toAntisymmetrization (· ≤ ·) ⟨Q, q⟩ := rfl

/-- Induction principle for `QuotientObject X`. -/
@[elab_as_elim]
protected theorem ind {X : C} {p : QuotientObject X → Prop}
    (h : ∀ ⦃Q : C⦄ (q : X ⟶ Q) [Epi q], p (QuotientObject.mk q)) (x : QuotientObject X) :
    p x := by
  induction x using Antisymmetrization.ind with
  | _ d => exact h d.hom

/-- Binary induction principle for `QuotientObject X`. -/
@[elab_as_elim]
protected theorem ind₂ {X : C} {p : QuotientObject X → QuotientObject X → Prop}
    (h : ∀ ⦃Q₁ Q₂ : C⦄ (q₁ : X ⟶ Q₁) [Epi q₁] (q₂ : X ⟶ Q₂) [Epi q₂],
      p (QuotientObject.mk q₁) (QuotientObject.mk q₂))
    (x y : QuotientObject X) : p x y := by
  induction x using QuotientObject.ind with
  | _ q₁ =>
    induction y using QuotientObject.ind with
    | _ q₂ => exact h q₁ q₂

/-- Order-top structure on `QuotientObject X` with largest element `QuotientObject.mk (𝟙 X)`. -/
instance instOrderTop (X : C) : OrderTop (QuotientObject X) where
  top := mk (𝟙 X)
  le_top x := by
    induction x using QuotientObject.ind with
    | _ q => exact ⟨q, Category.id_comp q⟩

/-- `QuotientObject X` is inhabited by `⊤ = QuotientObject.mk (𝟙 X)`. -/
instance instInhabited (X : C) : Inhabited (QuotientObject X) := ⟨⊤⟩

/-- The top quotient object of `X` is represented by `𝟙 X`. -/
theorem top_eq_mk_id (X : C) : (⊤ : QuotientObject X) = QuotientObject.mk (𝟙 X) := rfl

/-- The identity morphism `𝟙 X` represents the top quotient object `⊤ : QuotientObject X`. -/
@[simp, grind =]
theorem mk_id (X : C) : QuotientObject.mk (𝟙 X) = ⊤ := rfl

/-- One quotient object `mk q'` is at most `mk q` if and only if `q'` factors through `q`. -/
@[grind =]
theorem mk_le_mk_iff {X Q Q' : C} (q : X ⟶ Q) [Epi q] (q' : X ⟶ Q') [Epi q'] :
    QuotientObject.mk q' ≤ QuotientObject.mk q ↔ ∃ h : Q ⟶ Q', q ≫ h = q' := Iff.rfl

/-- Exhibiting `h : Q ⟶ Q'` with `q ≫ h = q'` witnesses `mk q' ≤ mk q`. -/
theorem mk_le_mk_of_comm {X Q Q' : C} {q : X ⟶ Q} [Epi q] {q' : X ⟶ Q'} [Epi q']
    (h : Q ⟶ Q') (w : q ≫ h = q') : QuotientObject.mk q' ≤ QuotientObject.mk q :=
  ⟨h, w⟩

/-- Two epimorphisms out of `X` represent the same quotient object if and only if there is an
isomorphism `e : Q ≅ Q'` satisfying `q ≫ e.hom = q'`. -/
theorem mk_eq_mk_iff_iso {X Q Q' : C} (q : X ⟶ Q) [Epi q] (q' : X ⟶ Q') [Epi q'] :
    QuotientObject.mk q = QuotientObject.mk q' ↔ ∃ e : Q ≅ Q', q ≫ e.hom = q' := by
  change toAntisymmetrization (· ≤ ·) (⟨Q, q⟩ : EpiUnder X) =
    toAntisymmetrization (· ≤ ·) (⟨Q', q'⟩ : EpiUnder X) ↔ _
  rw [toAntisymmetrization_eq, EpiUnder.antisymmRel_iff_exists_iso]

/-- Two epimorphisms out of `X` represent the same quotient object if and only if they are
isomorphic as objects of `Under X`. -/
theorem mk_eq_mk_iff {X Q Q' : C} (q : X ⟶ Q) [Epi q] (q' : X ⟶ Q') [Epi q'] :
    QuotientObject.mk q = QuotientObject.mk q' ↔ Nonempty (Under.mk q ≅ Under.mk q') := by
  rw [mk_eq_mk_iff_iso]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨Under.isoMk e he⟩, fun ⟨i⟩ ↦ ⟨(Under.forget X).mapIso i, Under.w i.hom⟩⟩

/-- An isomorphism `e : Q ≅ Q'` commuting with `q` and `q'` witnesses equality of quotient
objects. -/
theorem mk_eq_mk_of_comm {X Q Q' : C} (q : X ⟶ Q) [Epi q] (q' : X ⟶ Q') [Epi q']
    (e : Q ≅ Q') (w : q ≫ e.hom = q') : QuotientObject.mk q = QuotientObject.mk q' :=
  (mk_eq_mk_iff_iso q q').mpr ⟨e, w⟩

/-- Chosen representative target object in `C` for a quotient object `q : QuotientObject X`. -/
@[expose]
noncomputable def obj {X : C} (q : QuotientObject X) : C :=
  (ofAntisymmetrization (· ≤ ·) q).right

/-- Chosen representative epimorphism `X ⟶ q.obj` for a quotient object `q : QuotientObject X`. -/
@[expose]
noncomputable def arrow {X : C} (q : QuotientObject X) : X ⟶ q.obj :=
  (ofAntisymmetrization (· ≤ ·) q).hom

/-- The representative morphism `q.arrow` of a quotient object is an epimorphism. -/
instance instEpiArrow {X : C} (q : QuotientObject X) : Epi q.arrow :=
  (ofAntisymmetrization (· ≤ ·) q).epi_hom

/-- Reconstructing a quotient object from its chosen representative arrow yields the original
quotient object. -/
@[simp, grind =]
theorem mk_arrow {X : C} (q : QuotientObject X) : QuotientObject.mk q.arrow = q :=
  toAntisymmetrization_ofAntisymmetrization (· ≤ ·) q

/-- Canonical isomorphism `(QuotientObject.mk q).obj ≅ Q` between the chosen representative of
`QuotientObject.mk q` and `Q`. -/
@[expose]
noncomputable def underlyingIso {X Q : C} (q : X ⟶ Q) [Epi q] :
    (QuotientObject.mk q).obj ≅ Q :=
  ((mk_eq_mk_iff_iso (QuotientObject.mk q).arrow q).mp (mk_arrow (QuotientObject.mk q))).choose

/-- Precomposing `(underlyingIso q).hom` with `(QuotientObject.mk q).arrow` recovers `q`. -/
@[reassoc (attr := simp)]
theorem arrow_underlyingIso_hom {X Q : C} (q : X ⟶ Q) [Epi q] :
    (QuotientObject.mk q).arrow ≫ (underlyingIso q).hom = q :=
  ((mk_eq_mk_iff_iso (QuotientObject.mk q).arrow q).mp (mk_arrow (QuotientObject.mk q))).choose_spec

/-- Postcomposing `q` with `(underlyingIso q).inv` yields `(QuotientObject.mk q).arrow`. -/
@[reassoc (attr := simp)]
theorem comp_underlyingIso_inv {X Q : C} (q : X ⟶ Q) [Epi q] :
    q ≫ (underlyingIso q).inv = (QuotientObject.mk q).arrow :=
  (Iso.comp_inv_eq _).mpr (arrow_underlyingIso_hom q).symm

/-- Transition morphism `y.obj ⟶ x.obj` witnessing an inequality `x ≤ y` in `QuotientObject X`. -/
@[expose]
noncomputable def ofLE {X : C} (x y : QuotientObject X) (h : x ≤ y) : y.obj ⟶ x.obj :=
  ((mk_le_mk_iff y.arrow x.arrow).mp (by simpa only [mk_arrow] using h)).choose

/-- Precomposing the transition morphism `ofLE x y h` with `y.arrow` yields `x.arrow`. -/
@[reassoc (attr := simp)]
theorem arrow_ofLE {X : C} (x y : QuotientObject X) (h : x ≤ y) :
    y.arrow ≫ ofLE x y h = x.arrow :=
  ((mk_le_mk_iff y.arrow x.arrow).mp (by simpa only [mk_arrow] using h)).choose_spec

/-- Every transition morphism `ofLE x y h` between quotient objects is an epimorphism. -/
instance instEpiOfLE {X : C} (x y : QuotientObject X) (h : x ≤ y) : Epi (ofLE x y h) :=
  epi_of_epi_fac (arrow_ofLE x y h)

/-- A morphism `f : X ⟶ Y` factors through the chosen representative `(QuotientObject.mk q).arrow`
if and only if it factors through `q`. -/
theorem factors_mk_iff {X Q Y : C} (q : X ⟶ Q) [Epi q] (f : X ⟶ Y) :
    (∃ g : (QuotientObject.mk q).obj ⟶ Y, (QuotientObject.mk q).arrow ≫ g = f) ↔
      ∃ g : Q ⟶ Y, q ≫ g = f :=
  ⟨fun ⟨g, hg⟩ ↦ ⟨(underlyingIso q).inv ≫ g, by rw [comp_underlyingIso_inv_assoc, hg]⟩,
    fun ⟨g, hg⟩ ↦ ⟨(underlyingIso q).hom ≫ g, by rw [arrow_underlyingIso_hom_assoc, hg]⟩⟩

/-- The quotient object `QuotientObject.mk q` equals `⊤` if and only if `q` is an isomorphism. -/
@[simp, grind =]
theorem mk_eq_top_iff {X Q : C} (q : X ⟶ Q) [Epi q] :
    QuotientObject.mk q = ⊤ ↔ IsIso q := by
  rw [top_eq_mk_id, mk_eq_mk_iff_iso]
  refine ⟨?_, fun hq ↦ ⟨(asIso q).symm, by simp⟩⟩
  rintro ⟨e, he⟩
  have hq : q = e.inv := (Iso.comp_hom_eq_id e).mp (by simpa using he)
  exact hq ▸ inferInstance

/-- A quotient object equals `⊤` if and only if its representative arrow is an isomorphism. -/
theorem eq_top_iff_isIso_arrow {X : C} (x : QuotientObject X) :
    x = ⊤ ↔ IsIso x.arrow := by
  conv_lhs => rw [← x.mk_arrow]
  exact mk_eq_top_iff x.arrow

/-- The representative arrow of `⊤ : QuotientObject X` is an isomorphism. -/
instance instIsIsoTopArrow (X : C) : IsIso (⊤ : QuotientObject X).arrow :=
  (eq_top_iff_isIso_arrow ⊤).mp rfl

/-- The quotient object `QuotientObject.mk q` is strictly below `⊤` (proper) if and only if `q`
is not an isomorphism. -/
@[simp, grind =]
theorem mk_lt_top_iff {X Q : C} (q : X ⟶ Q) [Epi q] :
    QuotientObject.mk q < ⊤ ↔ ¬ IsIso q := by
  rw [lt_top_iff_ne_top, Ne, mk_eq_top_iff]

/-- A quotient object is strictly below `⊤` (proper) if and only if its representative arrow is not
an isomorphism. -/
theorem lt_top_iff_not_isIso_arrow {X : C} (x : QuotientObject X) :
    x < ⊤ ↔ ¬ IsIso x.arrow := by
  rw [lt_top_iff_ne_top, Ne, eq_top_iff_isIso_arrow]

/-- Coatoms of `QuotientObject X` are precisely maximal proper quotient objects (`x < ⊤` with no
strictly larger proper quotient object). -/
theorem isCoatom_iff {X : C} (x : QuotientObject X) :
    IsCoatom x ↔ x < ⊤ ∧ ∀ y : QuotientObject X, x < y → y = ⊤ := by
  rw [IsCoatom, lt_top_iff_ne_top]

/-- Order isomorphism between `QuotientObject X` and `Subobject (Opposite.op X)` sending
`[q : X ⟶ Q]` to `[q.op : op Q ⟶ op X]`. -/
@[expose]
noncomputable def orderIsoSubobjectOp (X : C) :
    QuotientObject X ≃o Subobject (Opposite.op X) where
  toFun := Quotient.lift (fun d : EpiUnder X ↦ Subobject.mk d.hom.op) fun _ _ h ↦ by
    rcases h with ⟨⟨k₂, hk₂⟩, ⟨k₁, hk₁⟩⟩
    exact le_antisymm
      (Subobject.mk_le_mk_of_comm k₂.op (by rw [← op_comp, hk₂]))
      (Subobject.mk_le_mk_of_comm k₁.op (by rw [← op_comp, hk₁]))
  invFun := Subobject.lift (fun ⦃A : Cᵒᵖ⦄ (m : A ⟶ Opposite.op X) [Mono m] ↦ mk m.unop)
    fun _ _ f g _ _ i hi ↦ (mk_eq_mk_of_comm g.unop f.unop i.unop
      (by simpa only [Iso.unop_hom, ← unop_comp] using congrArg Quiver.Hom.unop hi)).symm
  left_inv x := by induction x using QuotientObject.ind with | _ _ => rfl
  right_inv s := by induction s using Subobject.ind with | _ _ => rfl
  map_rel_iff' {x y} := by
    induction x, y using QuotientObject.ind₂ with
    | _ q₁ q₂ =>
      change Subobject.mk q₁.op ≤ Subobject.mk q₂.op ↔ mk q₁ ≤ mk q₂
      rw [mk_le_mk_iff]
      exact ⟨fun h ↦ ⟨(Subobject.ofMkLEMk q₁.op q₂.op h).unop, by
          simpa only [unop_comp, Quiver.Hom.unop_op] using
            congrArg Quiver.Hom.unop (Subobject.ofMkLEMk_comp h)⟩,
        fun ⟨k, hk⟩ ↦ Subobject.mk_le_mk_of_comm k.op (by rw [← op_comp, hk])⟩

/-- `orderIsoSubobjectOp X` sends `QuotientObject.mk q` to `Subobject.mk q.op`. -/
@[simp, grind =]
theorem orderIsoSubobjectOp_apply {X Q : C} (q : X ⟶ Q) [Epi q] :
    orderIsoSubobjectOp X (QuotientObject.mk q) = Subobject.mk q.op := rfl

/-- `(orderIsoSubobjectOp X).symm` sends `Subobject.mk m` to `QuotientObject.mk m.unop`. -/
@[simp, grind =]
theorem orderIsoSubobjectOp_symm_apply {X : C} {A : Cᵒᵖ} (m : A ⟶ Opposite.op X) [Mono m] :
    (orderIsoSubobjectOp X).symm (Subobject.mk m) = QuotientObject.mk m.unop := rfl

end QuotientObject

end QuotientObject

/-! ### 2. Pushouts and Finite Wide Pushouts of Epimorphisms -/

section EpiPushout

variable {C : Type u} [Category.{v} C]

namespace IsPushout

variable {X Q₁ Q₂ P : C} {q₁ : X ⟶ Q₁} {q₂ : X ⟶ Q₂} {inl : Q₁ ⟶ P} {inr : Q₂ ⟶ P}

/-- In a pushout square `IsPushout q₁ q₂ inl inr`, if `q₂` is an epimorphism then `inl` is an
epimorphism. -/
theorem epi_inl (h : _root_.CategoryTheory.IsPushout q₁ q₂ inl inr) [Epi q₂] : Epi inl :=
  PushoutCocone.epi_inl_of_is_pushout_of_epi h.isColimit

/-- In a pushout square `IsPushout q₁ q₂ inl inr`, if `q₁` is an epimorphism then `inr` is an
epimorphism. -/
theorem epi_inr (h : _root_.CategoryTheory.IsPushout q₁ q₂ inl inr) [Epi q₁] : Epi inr :=
  PushoutCocone.epi_inr_of_is_pushout_of_epi h.isColimit

/-- The diagonal composite `q₁ ≫ inl` of a pushout of two epimorphisms is an epimorphism. -/
theorem epi_comp_inl (h : _root_.CategoryTheory.IsPushout q₁ q₂ inl inr) [Epi q₁] [Epi q₂] :
    Epi (q₁ ≫ inl) :=
  @epi_comp _ _ _ _ _ q₁ _ inl (epi_inl h)

/-- The diagonal composite `q₂ ≫ inr` of a pushout of two epimorphisms is an epimorphism. -/
theorem epi_comp_inr (h : _root_.CategoryTheory.IsPushout q₁ q₂ inl inr) [Epi q₁] [Epi q₂] :
    Epi (q₂ ≫ inr) :=
  @epi_comp _ _ _ _ _ q₂ _ inr (epi_inr h)

/-- For a pushout square `IsPushout q₁ q₂ inl inr` of two epimorphisms out of `X`, the diagonal
composite `q₁ ≫ inl` represents the greatest lower bound of `QuotientObject.mk q₁` and
`QuotientObject.mk q₂` in `QuotientObject X`. -/
theorem isGLB_quotientObject [Epi q₁] [Epi q₂]
    (h : _root_.CategoryTheory.IsPushout q₁ q₂ inl inr) :
    have := epi_comp_inl h
    IsGLB {QuotientObject.mk q₁, QuotientObject.mk q₂} (QuotientObject.mk (q₁ ≫ inl)) := by
  have := epi_comp_inl h
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rintro y (rfl | rfl)
    · exact ⟨inl, rfl⟩
    · exact ⟨inr, h.w.symm⟩
  · induction z using QuotientObject.ind with
    | _ q =>
      obtain ⟨f₁, hf₁⟩ := (QuotientObject.mk_le_mk_iff q₁ q).mp (hz (Set.mem_insert _ _))
      obtain ⟨f₂, hf₂⟩ := (QuotientObject.mk_le_mk_iff q₂ q).mp
        (hz (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      exact ⟨h.desc f₁ f₂ (hf₁.trans hf₂.symm), by rw [Category.assoc, h.inl_desc, hf₁]⟩

/-- Yoneda Hom-range intersection: for any pushout square `IsPushout q₁ q₂ inl inr` and target
`Y : C`, the morphisms `X ⟶ Y` factoring through the pushout composite `q₁ ≫ inl` are precisely
those factoring through both `q₁` and `q₂`. -/
theorem range_comp_eq_inter (h : _root_.CategoryTheory.IsPushout q₁ q₂ inl inr) (Y : C) :
    Set.range (fun f : P ⟶ Y ↦ (q₁ ≫ inl) ≫ f) =
      Set.range (fun f : Q₁ ⟶ Y ↦ q₁ ≫ f) ∩ Set.range (fun f : Q₂ ⟶ Y ↦ q₂ ≫ f) := by
  ext g
  simp only [Set.mem_range, Set.mem_inter_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨⟨inl ≫ f, by rw [← Category.assoc, hf]⟩,
      ⟨inr ≫ f, by rw [← Category.assoc, ← h.w, hf]⟩⟩,
    fun ⟨⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩ ↦ ⟨h.desc f₁ f₂ (hf₁.trans hf₂.symm),
      by rw [Category.assoc, h.inl_desc, hf₁]⟩⟩

end IsPushout

/-- Precomposition with an epimorphism `q : X ⟶ Q` is injective on `Q ⟶ Y`, so the range of
`f ↦ q ≫ f` inside `X ⟶ Y` has the same `Nat.card` as `Q ⟶ Y`. -/
theorem natCard_range_epi_comp {X Q : C} (q : X ⟶ Q) [Epi q] (Y : C) :
    Nat.card (Set.range (fun f : Q ⟶ Y ↦ q ≫ f)) = Nat.card (Q ⟶ Y) :=
  Nat.card_congr (Equiv.ofInjective (fun f : Q ⟶ Y ↦ q ≫ f) fun _ _ h ↦ (cancel_epi q).mp h).symm

end EpiPushout

namespace Limits

section WidePushoutEpi

variable {C : Type u} [Category.{v} C]

/-- Any wide span over an empty index type `J` admits a wide pushout with cocone point `X`. -/
theorem hasWidePushout_of_isEmpty {J : Type w} [IsEmpty J] (X : C) (objs : J → C)
    (arrows : ∀ j, X ⟶ objs j) : HasWidePushout X objs arrows := by
  let F := WidePushoutShape.wideSpan X objs arrows
  let c : Cocone F := WidePushoutShape.mkCocone (F := F) (𝟙 X)
    (fun j ↦ isEmptyElim j) (fun j ↦ isEmptyElim j)
  refine HasColimit.mk ⟨c, { desc := fun s ↦ s.ι.app none, fac := ?_, uniq := ?_ }⟩
  · rintro s (_ | j)
    · exact Category.id_comp _
    · exact isEmptyElim j
  · intro s m hm
    simpa [c] using hm none

/-- Over an empty index type `J`, the head morphism `WidePushout.head arrows` into the wide pushout
is an isomorphism. -/
scoped instance isIso_widePushout_head_of_isEmpty {J : Type w} [IsEmpty J] {X : C} {objs : J → C}
    (arrows : ∀ j, X ⟶ objs j) [HasWidePushout X objs arrows] :
    IsIso (WidePushout.head arrows) := by
  refine ⟨⟨WidePushout.desc (𝟙 X) (fun j ↦ isEmptyElim j) (fun j ↦ isEmptyElim j),
    WidePushout.head_desc _ _ _ _, ?_⟩⟩
  refine WidePushout.hom_ext _ _ _ (fun j ↦ isEmptyElim j) ?_
  rw [← Category.assoc, WidePushout.head_desc, Category.id_comp, Category.comp_id]

/-- Any wide span over a singleton (`Unique`) index type `J` admits a wide pushout with cocone
point `objs default`. -/
theorem hasWidePushout_of_unique {J : Type w} [Unique J] (X : C) (objs : J → C)
    (arrows : ∀ j, X ⟶ objs j) : HasWidePushout X objs arrows := by
  let j₀ : J := default
  let F := WidePushoutShape.wideSpan X objs arrows
  let c : Cocone F := WidePushoutShape.mkCocone (F := F) (arrows j₀)
    (fun j ↦ eqToHom (congrArg objs (Unique.eq_default j)))
    (fun j ↦ by obtain rfl : j = j₀ := Unique.eq_default j; simp [F])
  refine HasColimit.mk ⟨c, { desc := fun s ↦ s.ι.app (some j₀), fac := ?_, uniq := ?_ }⟩
  · rintro s (_ | j)
    · exact s.w (.init j₀)
    · obtain rfl : j = j₀ := Unique.eq_default j
      exact Category.id_comp _
  · intro s m hm
    have h₀ := hm (some j₀)
    dsimp [c] at h₀
    exact (Category.id_comp m).symm.trans h₀

/-- The head morphism `WidePushout.head arrows` of a wide pushout of epimorphisms is an
epimorphism. -/
scoped instance epi_widePushout_head {J : Type w} {X : C} {objs : J → C}
    (arrows : ∀ j, X ⟶ objs j) [HasWidePushout X objs arrows] [∀ j, Epi (arrows j)] :
    Epi (WidePushout.head arrows) where
  left_cancellation g₁ g₂ h :=
    WidePushout.hom_ext arrows g₁ g₂
      (fun j ↦ (cancel_epi (arrows j)).mp (by rw [WidePushout.arrow_ι_assoc, h,
        WidePushout.arrow_ι_assoc])) h

/-- Every leg `WidePushout.ι arrows j` of a wide pushout of epimorphisms is an epimorphism. -/
scoped instance epi_widePushout_ι {J : Type w} {X : C} {objs : J → C}
    (arrows : ∀ j, X ⟶ objs j) [HasWidePushout X objs arrows] [∀ j, Epi (arrows j)] (j : J) :
    Epi (WidePushout.ι arrows j) where
  left_cancellation u v h :=
    (cancel_epi (WidePushout.head arrows)).mp
      (by rw [← WidePushout.arrow_ι_assoc arrows j, h, WidePushout.arrow_ι_assoc])

/-- For any wide pushout of epimorphisms `arrows : ∀ j : J, X ⟶ objs j`, the diagonal head
morphism `WidePushout.head arrows` represents the greatest lower bound of the family
`QuotientObject.mk (arrows j)` in `QuotientObject X`. -/
theorem isGLB_quotientObject_widePushout_head {J : Type w} {X : C} {objs : J → C}
    (arrows : ∀ j, X ⟶ objs j) [HasWidePushout X objs arrows] [∀ j, Epi (arrows j)] :
    IsGLB (Set.range fun j : J ↦ QuotientObject.mk (arrows j))
      (QuotientObject.mk (WidePushout.head arrows)) := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨WidePushout.ι arrows j, WidePushout.arrow_ι arrows j⟩
  · induction z using QuotientObject.ind with
    | _ q =>
      have hj : ∀ j : J, ∃ f : objs j ⟶ _, arrows j ≫ f = q :=
        fun j ↦ (QuotientObject.mk_le_mk_iff (arrows j) q).mp (hz ⟨j, rfl⟩)
      exact ⟨WidePushout.desc q (fun j ↦ (hj j).choose) (fun j ↦ (hj j).choose_spec),
        WidePushout.head_desc _ _ _ _⟩

/-- Yoneda Hom-range intersection for wide pushouts: for any wide pushout of `arrows` out of `X`
and any target `Y : C`, the morphisms `X ⟶ Y` factoring through `WidePushout.head arrows` are
precisely those factoring through every `arrows j`. -/
theorem range_widePushout_head_comp {J : Type w} {X : C} {objs : J → C}
    (arrows : ∀ j, X ⟶ objs j) [HasWidePushout X objs arrows] (Y : C) :
    Set.range (fun f : widePushout X objs arrows ⟶ Y ↦ WidePushout.head arrows ≫ f) =
      ⋂ j : J, Set.range (fun f : objs j ⟶ Y ↦ arrows j ≫ f) := by
  ext g
  simp only [Set.mem_range, Set.mem_iInter]
  exact ⟨fun ⟨f, hf⟩ j ↦ ⟨WidePushout.ι arrows j ≫ f,
      by rw [← Category.assoc, WidePushout.arrow_ι, hf]⟩,
    fun hg ↦ ⟨WidePushout.desc g (fun j ↦ (hg j).choose) (fun j ↦ (hg j).choose_spec),
      WidePushout.head_desc _ _ _ _⟩⟩

/-- Finite wide pushouts of epimorphisms out of `X` are generated inductively from binary pushouts
of epimorphisms out of `X`. -/
theorem hasWidePushout_fin_of_hasPushout_epi {X : C}
    (hpush : ∀ {Q₁ Q₂ : C} (e₁ : X ⟶ Q₁) (e₂ : X ⟶ Q₂) [Epi e₁] [Epi e₂], HasPushout e₁ e₂)
    (m : ℕ) (objs : Fin m → C) (arrows : ∀ i, X ⟶ objs i) [∀ i, Epi (arrows i)] :
    HasWidePushout X objs arrows := by
  induction m with
  | zero => exact hasWidePushout_of_isEmpty X objs arrows
  | succ m ih =>
    let objs' : Fin m → C := fun i ↦ objs i.castSucc
    let arrows' : ∀ i : Fin m, X ⟶ objs' i := fun i ↦ arrows i.castSucc
    have : HasWidePushout X objs' arrows' := ih objs' arrows'
    let head' : X ⟶ widePushout X objs' arrows' := WidePushout.head arrows'
    let qLast : X ⟶ objs (Fin.last m) := arrows (Fin.last m)
    have : HasPushout head' qLast := hpush head' qLast
    let P : C := pushout head' qLast
    let inl : widePushout X objs' arrows' ⟶ P := pushout.inl head' qLast
    let inr : objs (Fin.last m) ⟶ P := pushout.inr head' qLast
    let F := WidePushoutShape.wideSpan X objs arrows
    let ιP : ∀ i : Fin (m + 1), objs i ⟶ P :=
      Fin.lastCases inr (fun j ↦ WidePushout.ι arrows' j ≫ inl)
    have hιP : ∀ i : Fin (m + 1), F.map (.init i) ≫ ιP i = head' ≫ inl := fun i ↦ by
      refine i.lastCases ?_ (fun j ↦ ?_)
      · change qLast ≫ ιP (Fin.last m) = head' ≫ inl
        simpa only [ιP, Fin.lastCases_last] using (pushout.condition (f := head') (g := qLast)).symm
      · change arrows' j ≫ ιP j.castSucc = head' ≫ inl
        simpa only [ιP, Fin.lastCases_castSucc] using WidePushout.arrow_ι_assoc arrows' j inl
    let c : Cocone F := WidePushoutShape.mkCocone (F := F) (head' ≫ inl) ιP hιP
    refine HasColimit.mk ⟨c, {
      desc := fun s ↦ pushout.desc
        (WidePushout.desc (s.ι.app none) (fun j ↦ s.ι.app (some j.castSucc))
          (fun j ↦ s.w (.init j.castSucc)))
        (s.ι.app (some (Fin.last m)))
        (by rw [WidePushout.head_desc]; exact (s.w (.init (Fin.last m))).symm),
      fac := ?_, uniq := ?_ }⟩
    · rintro s (_ | i)
      · dsimp [c]; rw [Category.assoc, pushout.inl_desc, WidePushout.head_desc]
      · refine i.lastCases ?_ (fun j ↦ ?_)
        · dsimp [c, ιP]; rw [Fin.lastCases_last, pushout.inr_desc]
        · dsimp [c, ιP]; rw [Fin.lastCases_castSucc, Category.assoc, pushout.inl_desc,
            WidePushout.ι_desc]
    · intro s k hk
      apply pushout.hom_ext
      · rw [pushout.inl_desc]
        refine WidePushout.hom_ext arrows' _ _ (fun j ↦ ?_) ?_
        · rw [WidePushout.ι_desc]
          have hkj := hk (some j.castSucc); dsimp [c, ιP] at hkj
          rwa [Fin.lastCases_castSucc, Category.assoc] at hkj
        · rw [WidePushout.head_desc]
          have hk0 := hk none; dsimp [c] at hk0
          rwa [Category.assoc] at hk0
      · rw [pushout.inr_desc]
        have hkl := hk (some (Fin.last m)); dsimp [c, ιP] at hkl
        rwa [Fin.lastCases_last] at hkl

end WidePushoutEpi

/-! ### 3. Categorical Coimages -/

section Coimage

variable {C : Type u} [Category.{v} C]

/-- A factorisation of a morphism `f = e ≫ m` through an epimorphism `e`. -/
structure EpiFactorisation {X Y : C} (f : X ⟶ Y) where
  /-- The intermediate object of the epimorphic factorisation. -/
  I : C
  /-- The epimorphism out of the domain `X`. -/
  e : X ⟶ I
  /-- Witness that `e` is an epimorphism. -/
  [e_epi : Epi e]
  /-- The morphism from the intermediate object `I` to the codomain `Y`. -/
  m : I ⟶ Y
  /-- The factorisation identity `e ≫ m = f`. -/
  fac : e ≫ m = f := by cat_disch

attribute [instance] EpiFactorisation.e_epi
attribute [reassoc (attr := simp)] EpiFactorisation.fac

namespace EpiFactorisation

/-- The tautological epimorphic factorisation of an epimorphism `f` through itself via `𝟙 Y`. -/
@[expose, simps]
def self {X Y : C} (f : X ⟶ Y) [Epi f] : EpiFactorisation f where
  I := Y
  e := f
  m := 𝟙 Y

/-- `EpiFactorisation f` is inhabited whenever `f` is an epimorphism. -/
instance instInhabited {X Y : C} (f : X ⟶ Y) [Epi f] : Inhabited (EpiFactorisation f) :=
  ⟨self f⟩

/-- In an epimorphic factorisation `f = e ≫ m`, the second factor `m` is uniquely determined by `I`
and `e`. -/
@[ext (iff := false)]
theorem ext {X Y : C} {f : X ⟶ Y} {F F' : EpiFactorisation f}
    (hI : F.I = F'.I) (he : F.e ≫ eqToHom hI = F'.e) : F = F' := by
  obtain ⟨_, Fe, Fm, Ffac⟩ := F
  obtain ⟨_, Fe', Fm', Ffac'⟩ := F'
  cases hI
  replace he : Fe = Fe' := by simpa using he
  subst he
  congr
  exact (cancel_epi Fe).mp (Ffac.trans Ffac'.symm)

/-- Dualizes an `EpiFactorisation` of `f` in `C` to a `MonoFactorisation` of `f.op` in `Cᵒᵖ`. -/
@[expose, simps]
def toMonoFactorisationOp {X Y : C} {f : X ⟶ Y} (F : EpiFactorisation f) :
    _root_.CategoryTheory.Limits.MonoFactorisation f.op where
  I := Opposite.op F.I
  m := F.e.op
  e := F.m.op
  fac := by rw [← op_comp, F.fac]

end EpiFactorisation

/-- Dualizes a `MonoFactorisation` of `g` in `Cᵒᵖ` to an `EpiFactorisation` of `g.unop` in `C`. -/
@[expose, simps]
def MonoFactorisation.toEpiFactorisationUnop {A B : Cᵒᵖ} {g : A ⟶ B}
    (F : _root_.CategoryTheory.Limits.MonoFactorisation g) : EpiFactorisation g.unop where
  I := Opposite.unop F.I
  e := F.m.unop
  m := F.e.unop
  fac := by rw [← unop_comp, F.fac]

/-- Universal property exhibiting `F : EpiFactorisation f` as a categorical coimage of `f`
(terminal among epimorphic factorisations, i.e., smallest quotient object through which `f`
factors). -/
structure IsCoimage {X Y : C} {f : X ⟶ Y} (F : EpiFactorisation f) where
  /-- Canonical comparison morphism from any epimorphic factorisation `F'` of `f` to `F`. -/
  lift : ∀ (F' : EpiFactorisation f), F'.I ⟶ F.I
  /-- The coimage epimorphism `F.e` factors through `F'.e` via `lift F'`. -/
  fac_lift : ∀ (F' : EpiFactorisation f), F'.e ≫ lift F' = F.e := by cat_disch

attribute [reassoc (attr := simp)] IsCoimage.fac_lift

namespace IsCoimage

/-- The comparison morphism `hF.lift F'` into a coimage automatically commutes with the second
factors `F.m` and `F'.m`. -/
@[reassoc (attr := simp)]
theorem lift_comp_m {X Y : C} {f : X ⟶ Y} {F : EpiFactorisation f}
    (hF : IsCoimage F) (F' : EpiFactorisation f) :
    hF.lift F' ≫ F.m = F'.m :=
  (cancel_epi F'.e).mp (by rw [hF.fac_lift_assoc, F.fac, F'.fac])

/-- Uniqueness of the comparison morphism `F'.I ⟶ F.I` into a coimage factorisation. -/
theorem lift_uniq {X Y : C} {f : X ⟶ Y} {F : EpiFactorisation f}
    (hF : IsCoimage F) (F' : EpiFactorisation f) (l : F'.I ⟶ F.I) (hl : F'.e ≫ l = F.e) :
    l = hF.lift F' :=
  (cancel_epi F'.e).mp (hl.trans (hF.fac_lift F').symm)

/-- Every comparison morphism `hF.lift F'` into a coimage is an epimorphism. -/
instance epi_lift {X Y : C} {f : X ⟶ Y} {F : EpiFactorisation f}
    (hF : IsCoimage F) (F' : EpiFactorisation f) : Epi (hF.lift F') :=
  epi_of_epi_fac (hF.fac_lift F')

/-- The tautological factorisation `EpiFactorisation.self f` of an epimorphism is a coimage. -/
@[expose, simps]
def self {X Y : C} (f : X ⟶ Y) [Epi f] : IsCoimage (EpiFactorisation.self f) where
  lift F' := F'.m
  fac_lift F' := F'.fac

/-- `IsCoimage (EpiFactorisation.self f)` is inhabited for every epimorphism `f`. -/
instance instInhabitedSelf {X Y : C} (f : X ⟶ Y) [Epi f] :
    Inhabited (IsCoimage (EpiFactorisation.self f)) := ⟨self f⟩

/-- Canonical isomorphism between the intermediate objects of any two coimages of `f`. -/
@[expose, simps]
def isoExt {X Y : C} {f : X ⟶ Y} {F F' : EpiFactorisation f}
    (hF : IsCoimage F) (hF' : IsCoimage F') : F.I ≅ F'.I where
  hom := hF'.lift F
  inv := hF.lift F'
  hom_inv_id := (cancel_epi F.e).mp (by simp)
  inv_hom_id := (cancel_epi F'.e).mp (by simp)

/-- `isoExt.hom` commutes with the epimorphic projections `e`. -/
@[reassoc]
theorem e_isoExt_hom {X Y : C} {f : X ⟶ Y} {F F' : EpiFactorisation f}
    (hF : IsCoimage F) (hF' : IsCoimage F') : F.e ≫ (isoExt hF hF').hom = F'.e := by simp

/-- `isoExt.inv` commutes with the epimorphic projections `e`. -/
@[reassoc]
theorem e_isoExt_inv {X Y : C} {f : X ⟶ Y} {F F' : EpiFactorisation f}
    (hF : IsCoimage F) (hF' : IsCoimage F') : F'.e ≫ (isoExt hF hF').inv = F.e := by simp

/-- `isoExt.hom` commutes with the second factors `m`. -/
@[reassoc]
theorem isoExt_hom_m {X Y : C} {f : X ⟶ Y} {F F' : EpiFactorisation f}
    (hF : IsCoimage F) (hF' : IsCoimage F') : (isoExt hF hF').hom ≫ F'.m = F.m := by simp

/-- `isoExt.inv` commutes with the second factors `m`. -/
@[reassoc]
theorem isoExt_inv_m {X Y : C} {f : X ⟶ Y} {F F' : EpiFactorisation f}
    (hF : IsCoimage F) (hF' : IsCoimage F') : (isoExt hF hF').inv ≫ F.m = F'.m := by simp

/-- Dualizes `IsCoimage F` in `C` to `IsImage F.toMonoFactorisationOp` in `Cᵒᵖ`. -/
@[expose, simps]
def toIsImageOp {X Y : C} {f : X ⟶ Y} {F : EpiFactorisation f} (hF : IsCoimage F) :
    _root_.CategoryTheory.Limits.IsImage F.toMonoFactorisationOp where
  lift G := (hF.lift (MonoFactorisation.toEpiFactorisationUnop G)).op
  lift_fac G := congrArg Quiver.Hom.op (hF.fac_lift (MonoFactorisation.toEpiFactorisationUnop G))

end IsCoimage

/-- Dualizes `IsImage G` in `Cᵒᵖ` to `IsCoimage (MonoFactorisation.toEpiFactorisationUnop G)` in
`C`. -/
@[expose, simps]
def IsImage.toIsCoimageUnop {A B : Cᵒᵖ} {g : A ⟶ B}
    {G : _root_.CategoryTheory.Limits.MonoFactorisation g}
    (hG : _root_.CategoryTheory.Limits.IsImage G) :
    IsCoimage (MonoFactorisation.toEpiFactorisationUnop G) where
  lift F' := (hG.lift F'.toMonoFactorisationOp).unop
  fac_lift F' := congrArg Quiver.Hom.unop (hG.lift_fac F'.toMonoFactorisationOp)

/-- Data exhibiting a categorical coimage factorisation of `f : X ⟶ Y`. -/
structure CoimageFactorisation {X Y : C} (f : X ⟶ Y) where
  /-- The underlying epimorphic factorisation of `f`. -/
  F : EpiFactorisation f
  /-- Witness that `F` satisfies the universal property of the coimage. -/
  isCoimage : IsCoimage F

/-- `CoimageFactorisation f` is inhabited whenever `f` is an epimorphism. -/
instance instInhabitedCoimageFactorisation {X Y : C} (f : X ⟶ Y) [Epi f] :
    Inhabited (CoimageFactorisation f) := ⟨⟨EpiFactorisation.self f, IsCoimage.self f⟩⟩

/-- `HasCoimage f` asserts that `f : X ⟶ Y` admits a categorical coimage factorisation. -/
class HasCoimage {X Y : C} (f : X ⟶ Y) : Prop where mk' ::
  /-- Existence of a `CoimageFactorisation` for `f`. -/
  exists_coimage : Nonempty (CoimageFactorisation f)

/-- Constructs `HasCoimage f` from an explicit `CoimageFactorisation f`. -/
theorem HasCoimage.mk {X Y : C} {f : X ⟶ Y} (F : CoimageFactorisation f) : HasCoimage f := ⟨⟨F⟩⟩

/-- Every epimorphism admits a categorical coimage (itself). -/
instance (priority := 100) epi_hasCoimage {X Y : C} (f : X ⟶ Y) [Epi f] : HasCoimage f :=
  HasCoimage.mk ⟨EpiFactorisation.self f, IsCoimage.self f⟩

/-- `HasCoimages C` asserts that every morphism in `C` admits a categorical coimage. -/
class HasCoimages (C : Type u) [Category.{v} C] : Prop where
  /-- Every morphism in `C` has a categorical coimage. -/
  has_coimage : ∀ {X Y : C} (f : X ⟶ Y), HasCoimage f

attribute [instance 100] HasCoimages.has_coimage

/-- Chosen `CoimageFactorisation` of `f` when `[HasCoimage f]`. -/
@[expose]
noncomputable def Coimage.coimageFactorisation {X Y : C} (f : X ⟶ Y) [HasCoimage f] :
    CoimageFactorisation f :=
  Classical.choice HasCoimage.exists_coimage

/-- Chosen `EpiFactorisation` underlying the categorical coimage of `f`. -/
@[expose]
noncomputable def Coimage.epiFactorisation {X Y : C} (f : X ⟶ Y) [HasCoimage f] :
    EpiFactorisation f :=
  (Coimage.coimageFactorisation f).F

/-- The categorical coimage object of a morphism `f : X ⟶ Y`. -/
@[expose]
noncomputable def coimage {X Y : C} (f : X ⟶ Y) [HasCoimage f] : C :=
  (Coimage.epiFactorisation f).I

/-- The canonical epimorphic projection `X ⟶ coimage f` onto the categorical coimage. -/
@[expose]
noncomputable def coimage.π {X Y : C} (f : X ⟶ Y) [HasCoimage f] : X ⟶ coimage f :=
  (Coimage.epiFactorisation f).e

/-- The coimage projection `coimage.π f` is an epimorphism. -/
instance coimage.epi_π {X Y : C} (f : X ⟶ Y) [HasCoimage f] : Epi (coimage.π f) :=
  (Coimage.epiFactorisation f).e_epi

/-- The canonical morphism `coimage f ⟶ Y` out of the categorical coimage. -/
@[expose]
noncomputable def coimage.ι {X Y : C} (f : X ⟶ Y) [HasCoimage f] : coimage f ⟶ Y :=
  (Coimage.epiFactorisation f).m

/-- The coimage projection `coimage.π f` followed by `coimage.ι f` equals `f`. -/
@[reassoc (attr := simp)]
theorem coimage.fac {X Y : C} (f : X ⟶ Y) [HasCoimage f] : coimage.π f ≫ coimage.ι f = f :=
  (Coimage.epiFactorisation f).fac

/-- Witness of the universal property `IsCoimage` for the chosen coimage factorisation of `f`. -/
@[expose]
noncomputable def coimage.isCoimage {X Y : C} (f : X ⟶ Y) [HasCoimage f] :
    IsCoimage (Coimage.epiFactorisation f) :=
  (Coimage.coimageFactorisation f).isCoimage

/-- Any epimorphic factorisation `F'` of `f` maps canonically to `coimage f`. -/
@[expose]
noncomputable def coimage.lift {X Y : C} {f : X ⟶ Y} [HasCoimage f]
    (F' : EpiFactorisation f) : F'.I ⟶ coimage f :=
  (coimage.isCoimage f).lift F'

/-- The comparison morphism `coimage.lift F'` is an epimorphism. -/
instance coimage.epi_lift {X Y : C} {f : X ⟶ Y} [HasCoimage f] (F' : EpiFactorisation f) :
    Epi (coimage.lift F') :=
  (coimage.isCoimage f).epi_lift F'

/-- Precomposing `coimage.lift F'` with `F'.e` yields the coimage projection `coimage.π f`. -/
@[reassoc (attr := simp)]
theorem coimage.e_lift {X Y : C} {f : X ⟶ Y} [HasCoimage f] (F' : EpiFactorisation f) :
    F'.e ≫ coimage.lift F' = coimage.π f :=
  (coimage.isCoimage f).fac_lift F'

/-- Postcomposing `coimage.lift F'` with `coimage.ι f` yields `F'.m`. -/
@[reassoc (attr := simp)]
theorem coimage.lift_ι {X Y : C} {f : X ⟶ Y} [HasCoimage f] (F' : EpiFactorisation f) :
    coimage.lift F' ≫ coimage.ι f = F'.m :=
  (coimage.isCoimage f).lift_comp_m F'

/-- Uniqueness of the comparison morphism `F'.I ⟶ coimage f`. -/
theorem coimage.lift_uniq {X Y : C} {f : X ⟶ Y} [HasCoimage f]
    (F' : EpiFactorisation f) (l : F'.I ⟶ coimage f) (hl : F'.e ≫ l = coimage.π f) :
    l = coimage.lift F' :=
  (coimage.isCoimage f).lift_uniq F' l hl

/-- The quotient object of `X` represented by `coimage.π f : X ⟶ coimage f`. -/
@[expose]
noncomputable def coimageQuotientObject {X Y : C} (f : X ⟶ Y) [HasCoimage f] :
    QuotientObject X :=
  QuotientObject.mk (coimage.π f)

/-- `coimageQuotientObject f` is the least quotient object of `X` through which `f` factors. -/
theorem coimageQuotientObject_le {X Y : C} {f : X ⟶ Y} [HasCoimage f]
    (F' : EpiFactorisation f) : coimageQuotientObject f ≤ QuotientObject.mk F'.e :=
  ⟨coimage.lift F', coimage.e_lift F'⟩

/-- A morphism `f` in `C` has a categorical coimage if and only if `f.op` in `Cᵒᵖ` has a
categorical image. -/
theorem hasCoimage_iff_hasImage_op {X Y : C} (f : X ⟶ Y) :
    HasCoimage f ↔ HasImage f.op :=
  ⟨fun ⟨⟨F, hF⟩⟩ ↦ ⟨⟨F.toMonoFactorisationOp, hF.toIsImageOp⟩⟩,
    fun ⟨⟨G, hG⟩⟩ ↦
      ⟨⟨MonoFactorisation.toEpiFactorisationUnop G, IsImage.toIsCoimageUnop hG⟩⟩⟩

/-- A category `C` has all categorical coimages if and only if `Cᵒᵖ` has all categorical images. -/
theorem hasCoimages_iff_hasImages_op : HasCoimages C ↔ HasImages Cᵒᵖ :=
  ⟨fun _ ↦ ⟨fun g ↦ by
      simpa only [Quiver.Hom.op_unop] using (hasCoimage_iff_hasImage_op g.unop).mp inferInstance⟩,
    fun _ ↦ ⟨fun f ↦ (hasCoimage_iff_hasImage_op f).mpr inferInstance⟩⟩

/-! ### 4. Monomorphism Characterizations via Coimages and Benchmark Witnesses -/

/-- In a category with coimages, the implication `IsIso (coimage.π f) → Mono f` holds for all
morphisms `f` if and only if every coimage inclusion `coimage.ι f` is a monomorphism. -/
theorem forall_isIso_coimage_π_imp_mono_iff_forall_mono_coimage_ι [HasCoimages C] :
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (coimage.π f) → Mono f) ↔
      (∀ ⦃X Y : C⦄ (f : X ⟶ Y), Mono (coimage.ι f)) := by
  refine ⟨fun h X Y f ↦ ?_, fun h X Y f hπ ↦ ?_⟩
  · let g : coimage f ⟶ Y := coimage.ι f
    apply h g
    let F' : EpiFactorisation f :=
      { I := coimage g, e := coimage.π f ≫ coimage.π g, m := coimage.ι g,
        fac := by rw [Category.assoc, coimage.fac, coimage.fac] }
    let u : coimage g ⟶ coimage f := coimage.lift F'
    have hu₁ : coimage.π g ≫ u = 𝟙 (coimage f) :=
      (cancel_epi (coimage.π f)).mp (by
        rw [← Category.assoc, show F'.e ≫ u = coimage.π f from coimage.e_lift F', Category.comp_id])
    have hu₂ : u ≫ coimage.π g = 𝟙 (coimage g) :=
      (cancel_epi (coimage.π g)).mp (by rw [← Category.assoc, hu₁, Category.id_comp,
        Category.comp_id])
    exact ⟨⟨u, hu₁, hu₂⟩⟩
  · rw [← coimage.fac f]
    have := h f
    exact mono_comp (coimage.π f) (coimage.ι f)

/-- If `f` is a monomorphism and admits a coimage, then `coimage.π f` is also a monomorphism. -/
theorem mono_coimage_π_of_mono {X Y : C} (f : X ⟶ Y) [HasCoimage f] [Mono f] :
    Mono (coimage.π f) :=
  mono_of_mono_fac (coimage.fac f)

/-- In a category with coimages, every monomorphism `f` has an isomorphic coimage projection
`coimage.π f` if and only if `C` is balanced. -/
theorem forall_mono_imp_isIso_coimage_π_iff_balanced [HasCoimages C] :
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Mono f], IsIso (coimage.π f)) ↔ Balanced C := by
  constructor
  · intro h
    refine ⟨?_⟩
    intro X Y f hmono hepi
    have : Mono f := hmono
    have : Epi f := hepi
    have : IsIso (coimage.π f) := h f
    let e : coimage f ≅ Y := IsCoimage.isoExt (coimage.isCoimage f) (IsCoimage.self f)
    have hfac : coimage.π f ≫ e.hom = f :=
      IsCoimage.e_isoExt_hom (coimage.isCoimage f) (IsCoimage.self f)
    rw [← hfac]
    exact IsIso.comp_isIso
  · intro hbal X Y f hmono
    have : Balanced C := hbal
    have : Mono f := hmono
    have : Mono (coimage.π f) := mono_coimage_π_of_mono f
    exact isIso_of_mono_of_epi (coimage.π f)

/-- In a balanced category with coimages where every `coimage.ι f` is a monomorphism, a morphism
`f` is a monomorphism if and only if its coimage projection `coimage.π f` is an isomorphism. -/
theorem mono_iff_isIso_coimage_π_of_balanced [HasCoimages C] [Balanced C]
    (hm : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Mono (coimage.ι f)) {X Y : C} (f : X ⟶ Y) :
    Mono f ↔ IsIso (coimage.π f) :=
  ⟨fun hmono ↦
      have := hmono
      forall_mono_imp_isIso_coimage_π_iff_balanced.mpr ‹Balanced C› f,
    forall_isIso_coimage_π_imp_mono_iff_forall_mono_coimage_ι.mpr hm f⟩

/-- If `Mono f ↔ IsIso (coimage.π f)`, then any non-monomorphism `f` has a non-isomorphic (proper)
coimage projection `coimage.π f`. -/
theorem not_isIso_coimage_π_of_not_mono {X Y : C} {f : X ⟶ Y} [HasCoimage f]
    (h : Mono f ↔ IsIso (coimage.π f)) (hf : ¬ Mono f) : ¬ IsIso (coimage.π f) :=
  fun hIso ↦ hf (h.mpr hIso)

/-- Under `Mono f ↔ IsIso (coimage.π f)`, any non-monomorphism `f` factors through a proper
epimorphism (`coimage.π f`). -/
theorem exists_not_isIso_epi_factors_of_not_mono {X Y : C} {f : X ⟶ Y} [HasCoimage f]
    (h : Mono f ↔ IsIso (coimage.π f)) (hf : ¬ Mono f) :
    ∃ (Q : C) (q : X ⟶ Q) (_ : Epi q), ¬ IsIso q ∧ ∃ g : Q ⟶ Y, q ≫ g = f :=
  ⟨coimage f, coimage.π f, inferInstance, not_isIso_coimage_π_of_not_mono h hf,
    coimage.ι f, coimage.fac f⟩

/-- If `f` factors through a proper epimorphism `q : X ⟶ Q` (`¬ IsIso q`), then `coimage.π f`
cannot be an isomorphism. -/
theorem not_isIso_coimage_π_of_not_isIso_epi_factors {X Y : C} {f : X ⟶ Y} [HasCoimage f]
    {Q : C} (q : X ⟶ Q) [Epi q] (hq : ¬ IsIso q) (hfac : ∃ g : Q ⟶ Y, q ≫ g = f) :
    ¬ IsIso (coimage.π f) := by
  rcases hfac with ⟨g, hg⟩
  intro hIso
  let F' : EpiFactorisation f := { I := Q, e := q, m := g, fac := hg }
  let r : Q ⟶ X := coimage.lift F' ≫ inv (coimage.π f)
  have hqr : q ≫ r = 𝟙 X := by
    rw [← Category.assoc, show F'.e ≫ coimage.lift F' = coimage.π f from coimage.e_lift F',
      IsIso.hom_inv_id]
  have hrq : r ≫ q = 𝟙 Q :=
    (cancel_epi q).mp (by rw [← Category.assoc, hqr, Category.id_comp, Category.comp_id])
  exact hq ⟨⟨r, hqr, hrq⟩⟩

/-- Under `Mono f ↔ IsIso (coimage.π f)`, if `f` factors through a proper epimorphism `q : X ⟶ Q`,
then `f` is not a monomorphism. -/
theorem not_mono_of_not_isIso_epi_factors {X Y : C} {f : X ⟶ Y} [HasCoimage f]
    (h : Mono f ↔ IsIso (coimage.π f)) {Q : C} (q : X ⟶ Q) [Epi q] (hq : ¬ IsIso q)
    (hfac : ∃ g : Q ⟶ Y, q ≫ g = f) : ¬ Mono f :=
  fun hm ↦ not_isIso_coimage_π_of_not_isIso_epi_factors q hq hfac (h.mp hm)

/-- In a balanced category with coimages where every `coimage.ι f` is a monomorphism, a morphism
`f : X ⟶ Y` fails to be a monomorphism if and only if it factors through a proper epimorphism out
of `X`. -/
theorem not_mono_iff_exists_not_isIso_epi_factors_of_balanced [HasCoimages C] [Balanced C]
    (hm : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Mono (coimage.ι f)) {X Y : C} (f : X ⟶ Y) :
    ¬ Mono f ↔ ∃ (Q : C) (q : X ⟶ Q) (_ : Epi q), ¬ IsIso q ∧ ∃ g : Q ⟶ Y, q ≫ g = f :=
  ⟨exists_not_isIso_epi_factors_of_not_mono (mono_iff_isIso_coimage_π_of_balanced hm f),
    fun ⟨Q, q, hq_epi, hq, hfac⟩ ↦
      have := hq_epi
      not_mono_of_not_isIso_epi_factors (mono_iff_isIso_coimage_π_of_balanced hm f)
        (Q := Q) q hq hfac⟩

end Coimage

namespace Types

/-- Canonical epimorphic factorisation of `f : X ⟶ Y` in `Type u` through `Quotient (Setoid.ker f)`.
-/
@[expose]
def epiFactorisation {X Y : Type u} (f : X ⟶ Y) : EpiFactorisation f where
  I := Quotient (Setoid.ker f)
  e := TypeCat.ofHom (Quotient.mk (Setoid.ker f))
  e_epi := (epi_iff_surjective _).mpr Quotient.mk_surjective
  m := TypeCat.ofHom (Quotient.lift f fun _ _ h ↦ h)
  fac := by ext; rfl

/-- `Types.epiFactorisation f` satisfies the universal property of the categorical coimage in
`Type u`. -/
@[expose]
noncomputable def isCoimage {X Y : Type u} (f : X ⟶ Y) : IsCoimage (epiFactorisation f) where
  lift F' :=
    have hsurj : Function.Surjective F'.e := (epi_iff_surjective F'.e).mp inferInstance
    TypeCat.ofHom fun z ↦ Quotient.mk (Setoid.ker f) (hsurj z).choose
  fac_lift F' := by
    have hsurj : Function.Surjective F'.e := (epi_iff_surjective F'.e).mp inferInstance
    ext x
    apply Quotient.sound
    change f (hsurj (F'.e x)).choose = f x
    have hfac := ConcreteCategory.congr_hom F'.fac
    rw [← hfac, ← hfac]
    exact congrArg F'.m (hsurj (F'.e x)).choose_spec

/-- Every morphism in `Type u` admits a categorical coimage. -/
instance instHasCoimage {X Y : Type u} (f : X ⟶ Y) : HasCoimage f :=
  HasCoimage.mk ⟨epiFactorisation f, isCoimage f⟩

/-- The category `Type u` has all categorical coimages. -/
instance instHasCoimages : HasCoimages (Type u) where
  has_coimage _ := inferInstance

/-- In `Type u`, the canonical map `coimage f ⟶ Y` out of the coimage is always a monomorphism. -/
instance mono_coimage_ι {X Y : Type u} (f : X ⟶ Y) : Mono (coimage.ι f) := by
  have hm : Mono (epiFactorisation f).m := by
    rw [mono_iff_injective]
    intro q₁ q₂ hq
    induction q₁ using Quotient.ind with
    | _ x₁ =>
      induction q₂ using Quotient.ind with
      | _ x₂ => exact Quotient.sound hq
  change Mono (Coimage.epiFactorisation f).m
  rw [← IsCoimage.isoExt_hom_m (coimage.isCoimage f) (isCoimage f)]
  exact mono_comp _ _

/-- In `Type u`, a morphism `f` is a monomorphism if and only if its coimage projection
`coimage.π f` is an isomorphism. -/
theorem mono_iff_isIso_coimage_π :
    ∀ ⦃X Y : Type u⦄ (f : X ⟶ Y), Mono f ↔ IsIso (coimage.π f) := fun _ _ f ↦
  ⟨fun _ ↦ by
      have hmono : Mono (coimage.π f) := mono_coimage_π_of_mono f
      exact (isIso_iff_bijective _).mpr
        ⟨(mono_iff_injective _).mp hmono, (epi_iff_surjective _).mp inferInstance⟩,
    fun _ ↦ by rw [← coimage.fac f]; exact mono_comp (coimage.π f) (coimage.ι f)⟩

end Types

section FinTwoBenchmark

/-- In the thin poset category `Fin 2`, every morphism is an epimorphism, so `Fin 2` admits all
categorical coimages. -/
instance instHasCoimagesFinTwo : HasCoimages (Fin 2) where
  has_coimage f :=
    have : Epi f := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
    inferInstance

/-- Every coimage inclusion `coimage.ι f` in `Fin 2` is a monomorphism. -/
theorem mono_coimage_ι_fin_two :
    ∀ ⦃X Y : Fin 2⦄ (f : X ⟶ Y), Mono (coimage.ι f) :=
  fun _ _ _ ↦ ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- In `Fin 2` (unlike `Type u`), `Mono (coimage.ι f)` holds universally while the converse
`Mono f → IsIso (coimage.π f)` fails on the unique morphism `0 ⟶ 1`. -/
theorem exists_mono_and_not_isIso_coimage_π_fin_two :
    ∃ (X Y : Fin 2) (f : X ⟶ Y), Mono f ∧ ¬ IsIso (coimage.π f) := by
  let f : (0 : Fin 2) ⟶ (1 : Fin 2) := homOfLE (by decide)
  have hf_epi : Epi f := ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩
  refine ⟨0, 1, f, ⟨fun _ _ _ ↦ Subsingleton.elim _ _⟩, fun hIso ↦ ?_⟩
  have hle : (1 : Fin 2) ≤ (0 : Fin 2) :=
    leOfHom (coimage.lift (EpiFactorisation.self f) ≫ inv (coimage.π f))
  exact absurd hle (by decide)

end FinTwoBenchmark

end Limits

end PaperLib.CategoryTheory
