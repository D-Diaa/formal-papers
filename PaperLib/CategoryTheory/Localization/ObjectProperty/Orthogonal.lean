module

public import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits
public import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Single-Object Hom-Orthogonals, Lattice Calculus, and Full-Subcategory Orthogonality

This module extends the theory of Hom-orthogonal object properties `P.rightOrthogonal`
($\mathcal{P}^\perp$) and `P.leftOrthogonal` (${}^\perp\mathcal{P}$) in categories with zero
morphisms. Building on Mathlib's Galois connection `gc_rightOrthogonal_leftOrthogonal` and
limit/colimit closure instances alongside TauCeti's retract-stability infrastructure, we establish:

- retract stability of quotient-closed object properties
  (`isStableUnderRetracts_of_isClosedUnderQuotients`), completing the dual to subobject-closed
  retract stability so that both `P.rightOrthogonal` and `P.leftOrthogonal` inherit
  `IsStableUnderRetracts` automatically;
- compatibility of full-subcategory strict image `P.strictMap X.ι` and inverse image along `X.ι`
  with intrinsic Hom-orthogonals in `X.FullSubcategory`;
- lattice join identities (`⊥`, binary `⊔`, indexed `⨆`) and invariance of Hom-orthogonals under
  `isoClosure` and `retractClosure`;
- single-object Hom-orthogonal classes `rightOrthogonalObj M` ($M^\perp$) and
  `leftOrthogonalObj M` (${}^\perp M$), opposite-category duality, double-orthogonal
  self-membership, triple-orthogonal stabilization, categorical closure instances, and zero-object
  and nontrivial-endomorphism behavior.

## Main declarations

- `PaperLib.CategoryTheory.ObjectProperty.isStableUnderRetracts_of_isClosedUnderQuotients`:
  every quotient-closed object property is stable under retracts.
- `PaperLib.CategoryTheory.ObjectProperty.inverseImage_ι_strictMap_ι`,
  `PaperLib.CategoryTheory.ObjectProperty.strictMap_ι_inverseImage_ι_eq_inf`,
  `PaperLib.CategoryTheory.ObjectProperty.strictMap_ι_inverseImage_ι`,
  `PaperLib.CategoryTheory.ObjectProperty.strictMap_ι_le`,
  `PaperLib.CategoryTheory.ObjectProperty.inverseImage_ι_rightOrthogonal_strictMap_ι`,
  `PaperLib.CategoryTheory.ObjectProperty.inverseImage_ι_leftOrthogonal_strictMap_ι`:
  strict image and inverse image along full-subcategory inclusions and compatibility with
  `rightOrthogonal` and `leftOrthogonal`.
- `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonal_bot`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonal_bot`,
  `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonal_sup`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonal_sup`,
  `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonal_iSup`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonal_iSup`,
  `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonal_isoClosure`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonal_isoClosure`,
  `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonal_retractClosure`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonal_retractClosure`:
  lattice join and isomorphism/retract closure identities for Hom-orthogonals.
- `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonalObj`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonalObj`,
  `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonalObj_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonalObj_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonalObj_iff_rightOrthogonalObj`,
  `PaperLib.CategoryTheory.ObjectProperty.le_rightOrthogonalObj_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.le_leftOrthogonalObj_iff`,
  `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonalObj_op`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonalObj_op`,
  `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonalObj_unop`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonalObj_unop`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonal_rightOrthogonalObj_self`,
  `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonal_leftOrthogonalObj_self`,
  `PaperLib.CategoryTheory.ObjectProperty.rightOrthogonal_leftOrthogonal_rightOrthogonalObj`,
  `PaperLib.CategoryTheory.ObjectProperty.leftOrthogonal_rightOrthogonal_leftOrthogonalObj`:
  single-object Hom-orthogonal classes $M^\perp$ and ${}^\perp M$, order characterizations,
  opposite-category duality, double-orthogonal self-membership, and triple-orthogonal
  stabilization.
-/

public section

namespace PaperLib.CategoryTheory.ObjectProperty

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.ObjectProperty

section GeneralCategory

universe v u

variable {C : Type u} [Category.{v} C]

/-- A property closed under quotients is stable under retracts, since the retraction of a retract
is an epimorphism. -/
scoped instance (priority := 100) isStableUnderRetracts_of_isClosedUnderQuotients
    (P : ObjectProperty C) [P.IsClosedUnderQuotients] : P.IsStableUnderRetracts where
  of_retract h hY := P.prop_of_epi h.r hY

/-- Pulling back the strict image of an object property `P` on `X.FullSubcategory` along the
inclusion functor `X.ι` recovers `P`. -/
@[simp, grind =]
lemma inverseImage_ι_strictMap_ι {X : ObjectProperty C} (P : ObjectProperty X.FullSubcategory) :
    (P.strictMap X.ι).inverseImage X.ι = P := by
  ext A
  simp only [prop_inverseImage_iff, strictMap_iff, ι_obj]
  exact ⟨by rintro ⟨B, hB, hBA⟩; exact FullSubcategory.ext hBA ▸ hB,
    fun hA ↦ ⟨A, hA, rfl⟩⟩

/-- Taking the strict image along `X.ι` of the inverse image of `Q : ObjectProperty C` yields the
infimum `Q ⊓ X`. -/
@[simp, grind =]
lemma strictMap_ι_inverseImage_ι_eq_inf (X Q : ObjectProperty C) :
    (Q.inverseImage X.ι).strictMap X.ι = Q ⊓ X := by
  ext Y
  simp only [strictMap_iff, prop_inverseImage_iff, ι_obj, prop_inf_iff]
  exact ⟨by rintro ⟨A, hQA, rfl⟩; exact ⟨hQA, A.property⟩,
    fun ⟨hQY, hXY⟩ ↦ ⟨⟨Y, hXY⟩, hQY, rfl⟩⟩

/-- When `Q ≤ X`, taking the strict image along `X.ι` of `Q.inverseImage X.ι` recovers `Q`. -/
lemma strictMap_ι_inverseImage_ι {X Q : ObjectProperty C} (hQX : Q ≤ X) :
    (Q.inverseImage X.ι).strictMap X.ι = Q := by
  rw [strictMap_ι_inverseImage_ι_eq_inf, inf_of_le_left hQX]

/-- Every strict image `P.strictMap X.ι` along the full-subcategory inclusion `X.ι` is contained in
`X`. -/
lemma strictMap_ι_le {X : ObjectProperty C} (P : ObjectProperty X.FullSubcategory) :
    P.strictMap X.ι ≤ X := by
  rintro _ ⟨A, _⟩
  exact A.property

end GeneralCategory

section Orthogonal

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- In a category with zero morphisms, the inverse image along `X.ι` of the right Hom-orthogonal of
`P.strictMap X.ι` coincides with the intrinsic right Hom-orthogonal `P.rightOrthogonal` in
`X.FullSubcategory`. -/
@[simp, grind =]
lemma inverseImage_ι_rightOrthogonal_strictMap_ι {X : ObjectProperty C}
    (P : ObjectProperty X.FullSubcategory) :
    (P.strictMap X.ι).rightOrthogonal.inverseImage X.ι = P.rightOrthogonal := by
  ext B
  simp only [prop_inverseImage_iff, rightOrthogonal_iff, strictMap_iff, ι_obj]
  refine ⟨fun h A f hPA ↦ ?_, fun h Y f ⟨A, hPA, hAY⟩ ↦ ?_⟩
  · apply hom_ext
    rw [zero_hom]
    exact h f.hom ⟨A, hPA, rfl⟩
  · subst hAY
    simpa using congr_arg InducedCategory.Hom.hom (h (homMk f) hPA)

/-- In a category with zero morphisms, the inverse image along `X.ι` of the left Hom-orthogonal of
`P.strictMap X.ι` coincides with the intrinsic left Hom-orthogonal `P.leftOrthogonal` in
`X.FullSubcategory`. -/
@[simp, grind =]
lemma inverseImage_ι_leftOrthogonal_strictMap_ι {X : ObjectProperty C}
    (P : ObjectProperty X.FullSubcategory) :
    (P.strictMap X.ι).leftOrthogonal.inverseImage X.ι = P.leftOrthogonal := by
  ext A
  simp only [prop_inverseImage_iff, leftOrthogonal_iff, strictMap_iff, ι_obj]
  refine ⟨fun h B f hPB ↦ ?_, fun h Y f ⟨B, hPB, hBY⟩ ↦ ?_⟩
  · apply hom_ext
    rw [zero_hom]
    exact h f.hom ⟨B, hPB, rfl⟩
  · subst hBY
    simpa using congr_arg InducedCategory.Hom.hom (h (homMk f) hPB)

/-- The right Hom-orthogonal of the empty property `⊥` is `⊤`. -/
@[simp]
theorem rightOrthogonal_bot : (⊥ : ObjectProperty C).rightOrthogonal = ⊤ :=
  (gc_rightOrthogonal_leftOrthogonal (C := C)).l_bot

/-- The left Hom-orthogonal of the empty property `⊥` is `⊤`. -/
@[simp]
theorem leftOrthogonal_bot : (⊥ : ObjectProperty C).leftOrthogonal = ⊤ :=
  (gc_rightOrthogonal_leftOrthogonal (C := C)).u_top

/-- The right Hom-orthogonal of a binary supremum is the infimum of the right Hom-orthogonals. -/
theorem rightOrthogonal_sup (P Q : ObjectProperty C) :
    (P ⊔ Q).rightOrthogonal = P.rightOrthogonal ⊓ Q.rightOrthogonal :=
  (gc_rightOrthogonal_leftOrthogonal (C := C)).l_sup

/-- The left Hom-orthogonal of a binary supremum is the infimum of the left Hom-orthogonals. -/
theorem leftOrthogonal_sup (P Q : ObjectProperty C) :
    (P ⊔ Q).leftOrthogonal = P.leftOrthogonal ⊓ Q.leftOrthogonal :=
  (gc_rightOrthogonal_leftOrthogonal (C := C)).u_inf

/-- The right Hom-orthogonal of an indexed supremum is the infimum of the right Hom-orthogonals. -/
theorem rightOrthogonal_iSup {ι : Sort*} (P : ι → ObjectProperty C) :
    (⨆ i, P i).rightOrthogonal = ⨅ i, (P i).rightOrthogonal :=
  (gc_rightOrthogonal_leftOrthogonal (C := C)).l_iSup

/-- The left Hom-orthogonal of an indexed supremum is the infimum of the left Hom-orthogonals. -/
theorem leftOrthogonal_iSup {ι : Sort*} (P : ι → ObjectProperty C) :
    (⨆ i, P i).leftOrthogonal = ⨅ i, (P i).leftOrthogonal :=
  (gc_rightOrthogonal_leftOrthogonal (C := C)).u_iInf

/-- Replacing a property by its isomorphism closure does not change its right Hom-orthogonal. -/
@[simp]
theorem rightOrthogonal_isoClosure (P : ObjectProperty C) :
    P.isoClosure.rightOrthogonal = P.rightOrthogonal := by
  refine le_antisymm (antitone_rightOrthogonal P.le_isoClosure)
    (fun Y hY X f ⟨X', hX', ⟨e⟩⟩ ↦ ?_)
  rw [← cancel_epi e.inv, comp_zero]
  exact hY (e.inv ≫ f) hX'

/-- Replacing a property by its isomorphism closure does not change its left Hom-orthogonal. -/
@[simp]
theorem leftOrthogonal_isoClosure (P : ObjectProperty C) :
    P.isoClosure.leftOrthogonal = P.leftOrthogonal := by
  refine le_antisymm (antitone_leftOrthogonal P.le_isoClosure)
    (fun X hX Y f ⟨Y', hY', ⟨e⟩⟩ ↦ ?_)
  rw [← cancel_mono e.hom, zero_comp]
  exact hX (f ≫ e.hom) hY'

/-- Replacing a property by its retract closure does not change its right Hom-orthogonal. -/
@[simp]
theorem rightOrthogonal_retractClosure (P : ObjectProperty C) :
    P.retractClosure.rightOrthogonal = P.rightOrthogonal :=
  le_antisymm (antitone_rightOrthogonal P.le_retractClosure)
    ((P.retractClosure.le_leftOrthogonal_iff_le_rightOrthogonal _).mp
      ((P.retractClosure_le_iff _).mpr P.le_leftOrthogonal_rightOrthogonal))

/-- Replacing a property by its retract closure does not change its left Hom-orthogonal. -/
@[simp]
theorem leftOrthogonal_retractClosure (P : ObjectProperty C) :
    P.retractClosure.leftOrthogonal = P.leftOrthogonal :=
  le_antisymm (antitone_leftOrthogonal P.le_retractClosure)
    ((le_leftOrthogonal_iff_le_rightOrthogonal _ P.retractClosure).mpr
      ((P.retractClosure_le_iff _).mpr P.le_rightOrthogonal_leftOrthogonal))

/-- For an object `M : C` in a category with zero morphisms, `rightOrthogonalObj M` ($M^\perp$) is
the property of objects `Y : C` such that every morphism `M ⟶ Y` vanishes. -/
@[expose] def rightOrthogonalObj (M : C) : ObjectProperty C :=
  (singleton M).rightOrthogonal

/-- Definitional unfolding of `rightOrthogonalObj` as `(singleton M).rightOrthogonal`. -/
lemma rightOrthogonalObj_def (M : C) :
    rightOrthogonalObj M = (singleton M).rightOrthogonal :=
  rfl

/-- An object `Y : C` belongs to `rightOrthogonalObj M` ($M^\perp$) if and only if every morphism
`M ⟶ Y` vanishes. -/
@[grind =]
lemma rightOrthogonalObj_iff (M Y : C) :
    rightOrthogonalObj M Y ↔ ∀ (f : M ⟶ Y), f = 0 := by
  simp only [rightOrthogonalObj_def, rightOrthogonal_iff, singleton_iff]
  exact ⟨fun h f ↦ h f rfl, by rintro h _ f rfl; exact h f⟩

/-- For an object `M : C` in a category with zero morphisms, `leftOrthogonalObj M` (${}^\perp M$)
is the property of objects `X : C` such that every morphism `X ⟶ M` vanishes. -/
@[expose] def leftOrthogonalObj (M : C) : ObjectProperty C :=
  (singleton M).leftOrthogonal

/-- Definitional unfolding of `leftOrthogonalObj` as `(singleton M).leftOrthogonal`. -/
lemma leftOrthogonalObj_def (M : C) :
    leftOrthogonalObj M = (singleton M).leftOrthogonal :=
  rfl

/-- An object `X : C` belongs to `leftOrthogonalObj M` (${}^\perp M$) if and only if every morphism
`X ⟶ M` vanishes. -/
@[grind =]
lemma leftOrthogonalObj_iff (M X : C) :
    leftOrthogonalObj M X ↔ ∀ (f : X ⟶ M), f = 0 := by
  simp only [leftOrthogonalObj_def, leftOrthogonal_iff, singleton_iff]
  exact ⟨fun h f ↦ h f rfl, by rintro h _ f rfl; exact h f⟩

/-- Symmetry between single-object left and right Hom-orthogonals: `X` belongs to
`leftOrthogonalObj M` (${}^\perp M$) if and only if `M` belongs to `rightOrthogonalObj X`
($X^\perp$). -/
lemma leftOrthogonalObj_iff_rightOrthogonalObj (M X : C) :
    leftOrthogonalObj M X ↔ rightOrthogonalObj X M := by
  rw [leftOrthogonalObj_iff, rightOrthogonalObj_iff]

/-- A property `P` is contained in `rightOrthogonalObj M` ($M^\perp$) if and only if `M` belongs to
`P.leftOrthogonal` (${}^\perp\mathcal{P}$). -/
lemma le_rightOrthogonalObj_iff (P : ObjectProperty C) (M : C) :
    P ≤ rightOrthogonalObj M ↔ P.leftOrthogonal M := by
  rw [rightOrthogonalObj_def, ← (singleton M).le_leftOrthogonal_iff_le_rightOrthogonal P,
    singleton_le_iff]

/-- A property `P` is contained in `leftOrthogonalObj M` (${}^\perp M$) if and only if `M` belongs
to `P.rightOrthogonal` ($\mathcal{P}^\perp$). -/
lemma le_leftOrthogonalObj_iff (P : ObjectProperty C) (M : C) :
    P ≤ leftOrthogonalObj M ↔ P.rightOrthogonal M := by
  rw [leftOrthogonalObj_def, P.le_leftOrthogonal_iff_le_rightOrthogonal (singleton M),
    singleton_le_iff]

/-- In the opposite category `Cᵒᵖ`, the opposite of `rightOrthogonalObj M` is
`leftOrthogonalObj (Opposite.op M)`. -/
lemma rightOrthogonalObj_op (M : C) :
    (rightOrthogonalObj M).op = leftOrthogonalObj (Opposite.op M) := by
  rw [rightOrthogonalObj_def, leftOrthogonalObj_def, ← leftOrthogonal_op, op_singleton]

/-- In the opposite category `Cᵒᵖ`, the opposite of `leftOrthogonalObj M` is
`rightOrthogonalObj (Opposite.op M)`. -/
lemma leftOrthogonalObj_op (M : C) :
    (leftOrthogonalObj M).op = rightOrthogonalObj (Opposite.op M) := by
  rw [leftOrthogonalObj_def, rightOrthogonalObj_def, ← rightOrthogonal_op, op_singleton]

/-- Un-oppositing `rightOrthogonalObj M` for `M : Cᵒᵖ` yields `leftOrthogonalObj M.unop`. -/
lemma rightOrthogonalObj_unop (M : Cᵒᵖ) :
    (rightOrthogonalObj M).unop = leftOrthogonalObj M.unop := by
  rw [rightOrthogonalObj_def, leftOrthogonalObj_def, ← leftOrthogonal_unop, unop_singleton]

/-- Un-oppositing `leftOrthogonalObj M` for `M : Cᵒᵖ` yields `rightOrthogonalObj M.unop`. -/
lemma leftOrthogonalObj_unop (M : Cᵒᵖ) :
    (leftOrthogonalObj M).unop = rightOrthogonalObj M.unop := by
  rw [leftOrthogonalObj_def, rightOrthogonalObj_def, ← rightOrthogonal_unop, unop_singleton]

/-- Every object `M` belongs to the left Hom-orthogonal of its right Hom-orthogonal
($M \in {}^\perp(M^\perp)$). -/
@[simp]
theorem leftOrthogonal_rightOrthogonalObj_self (M : C) :
    (rightOrthogonalObj M).leftOrthogonal M :=
  (le_rightOrthogonalObj_iff (rightOrthogonalObj M) M).mp le_rfl

/-- Every object `M` belongs to the right Hom-orthogonal of its left Hom-orthogonal
($M \in ({}^\perp M)^\perp$). -/
@[simp]
theorem rightOrthogonal_leftOrthogonalObj_self (M : C) :
    (leftOrthogonalObj M).rightOrthogonal M :=
  (le_leftOrthogonalObj_iff (leftOrthogonalObj M) M).mp le_rfl

/-- Triple-orthogonal stabilization for `rightOrthogonalObj`:
$({}^\perp(M^\perp))^\perp = M^\perp$. -/
@[simp]
theorem rightOrthogonal_leftOrthogonal_rightOrthogonalObj (M : C) :
    (rightOrthogonalObj M).leftOrthogonal.rightOrthogonal = rightOrthogonalObj M :=
  rightOrthogonal_leftOrthogonal_rightOrthogonal (singleton M)

/-- Triple-orthogonal stabilization for `leftOrthogonalObj`:
${}^\perp(({}^\perp M)^\perp) = {}^\perp M$. -/
@[simp]
theorem leftOrthogonal_rightOrthogonal_leftOrthogonalObj (M : C) :
    (leftOrthogonalObj M).rightOrthogonal.leftOrthogonal = leftOrthogonalObj M :=
  leftOrthogonal_rightOrthogonal_leftOrthogonal (singleton M)

/-- In a category with zero morphisms and a zero object, `rightOrthogonalObj M` ($M^\perp$)
contains all zero objects. -/
instance instContainsZeroRightOrthogonalObj [HasZeroObject C] (M : C) :
    (rightOrthogonalObj M).ContainsZero :=
  inferInstanceAs (singleton M).rightOrthogonal.ContainsZero

/-- In a category with zero morphisms and a zero object, `leftOrthogonalObj M` (${}^\perp M$)
contains all zero objects. -/
instance instContainsZeroLeftOrthogonalObj [HasZeroObject C] (M : C) :
    (leftOrthogonalObj M).ContainsZero :=
  inferInstanceAs (singleton M).leftOrthogonal.ContainsZero

/-- In any category with zero morphisms, `rightOrthogonalObj M` ($M^\perp$) is closed under
subobjects (monomorphisms). -/
instance instIsClosedUnderSubobjectsRightOrthogonalObj (M : C) :
    (rightOrthogonalObj M).IsClosedUnderSubobjects :=
  inferInstanceAs (singleton M).rightOrthogonal.IsClosedUnderSubobjects

/-- In any category with zero morphisms, `leftOrthogonalObj M` (${}^\perp M$) is closed under
quotients (epimorphisms). -/
instance instIsClosedUnderQuotientsLeftOrthogonalObj (M : C) :
    (leftOrthogonalObj M).IsClosedUnderQuotients :=
  inferInstanceAs (singleton M).leftOrthogonal.IsClosedUnderQuotients

/-- In any category with zero morphisms, `rightOrthogonalObj M` ($M^\perp$) is closed under limits
of any shape `J`. -/
instance instIsClosedUnderLimitsOfShapeRightOrthogonalObj {J : Type*} [Category* J] (M : C) :
    (rightOrthogonalObj M).IsClosedUnderLimitsOfShape J :=
  inferInstanceAs ((singleton M).rightOrthogonal.IsClosedUnderLimitsOfShape J)

/-- In any category with zero morphisms, `leftOrthogonalObj M` (${}^\perp M$) is closed under
colimits of any shape `J`. -/
instance instIsClosedUnderColimitsOfShapeLeftOrthogonalObj {J : Type*} [Category* J] (M : C) :
    (leftOrthogonalObj M).IsClosedUnderColimitsOfShape J :=
  inferInstanceAs ((singleton M).leftOrthogonal.IsClosedUnderColimitsOfShape J)

/-- If `M : C` is a zero object, every object `Y : C` belongs to `rightOrthogonalObj M`. -/
theorem rightOrthogonalObj_of_isZero_left {M : C} (hM : IsZero M) (Y : C) :
    rightOrthogonalObj M Y :=
  (rightOrthogonalObj_iff M Y).mpr fun f ↦ hM.eq_of_src f 0

/-- If `Y : C` is a zero object, `Y` belongs to `rightOrthogonalObj M` for every `M : C`. -/
theorem rightOrthogonalObj_of_isZero_right (M : C) {Y : C} (hY : IsZero Y) :
    rightOrthogonalObj M Y :=
  (rightOrthogonalObj_iff M Y).mpr fun f ↦ hY.eq_of_tgt f 0

/-- If `X : C` is a zero object, `X` belongs to `leftOrthogonalObj M` for every `M : C`. -/
theorem leftOrthogonalObj_of_isZero_left (M : C) {X : C} (hX : IsZero X) :
    leftOrthogonalObj M X :=
  (leftOrthogonalObj_iff M X).mpr fun f ↦ hX.eq_of_src f 0

/-- If `M : C` is a zero object, every object `X : C` belongs to `leftOrthogonalObj M`. -/
theorem leftOrthogonalObj_of_isZero_right {M : C} (hM : IsZero M) (X : C) :
    leftOrthogonalObj M X :=
  (leftOrthogonalObj_iff M X).mpr fun f ↦ hM.eq_of_tgt f 0

/-- If `M ⟶ M` is nontrivial, `M` does not belong to `rightOrthogonalObj M`. -/
theorem not_rightOrthogonalObj_self (M : C) [Nontrivial (M ⟶ M)] :
    ¬ rightOrthogonalObj M M :=
  fun h ↦ let ⟨f, hne⟩ := exists_ne (0 : M ⟶ M); hne ((rightOrthogonalObj_iff M M).mp h f)

/-- If `M ⟶ M` is nontrivial, `M` does not belong to `leftOrthogonalObj M`. -/
theorem not_leftOrthogonalObj_self (M : C) [Nontrivial (M ⟶ M)] :
    ¬ leftOrthogonalObj M M :=
  mt (leftOrthogonalObj_iff_rightOrthogonalObj M M).mp (not_rightOrthogonalObj_self M)

end Orthogonal

end PaperLib.CategoryTheory.ObjectProperty
