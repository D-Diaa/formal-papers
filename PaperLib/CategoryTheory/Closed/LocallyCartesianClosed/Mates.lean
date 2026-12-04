module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Adjoint Triples, Mate Identity Squares, and Mate–Counit Interchange

General 2-categorical calculus of mates and conjugates for adjunctions, uniqueness of adjoints, and
adjoint triples, providing foundational adjunction infrastructure for Beck–Chevalley
transformations and dependent pushforwards in locally Cartesian closed categories.

## Main definitions

- `PaperLib.CategoryTheory.TwoSquare.unitSquare`,
  `PaperLib.CategoryTheory.TwoSquare.counitSquare`: unit and counit 2-squares as mates of identity
  2-squares.

## Main results

- `PaperLib.CategoryTheory.TwoSquare.mateEquiv_hId`,
  `PaperLib.CategoryTheory.TwoSquare.mateEquiv_symm_vId`: mates of horizontal and vertical identity
  2-squares across `(adj, adj)`.
- `PaperLib.CategoryTheory.TwoSquare.unitSquare_vComp_counitSquare_eq_mateEquiv`,
  `PaperLib.CategoryTheory.TwoSquare.unitSquare_vComp_counitSquare`,
  `PaperLib.CategoryTheory.TwoSquare.counitSquare_hComp_unitSquare`: recovery of both triangle
  identities via mate pasting.
- `PaperLib.CategoryTheory.conjugateEquiv_eq_id_iff`,
  `PaperLib.CategoryTheory.conjugateEquiv_symm_eq_id_iff`: self-conjugate fixed-point criteria for
  natural endomorphisms of left and right adjoints.
- `PaperLib.CategoryTheory.TwoSquare.isIso_unitSquare_id`,
  `PaperLib.CategoryTheory.TwoSquare.not_isIso_unitSquare_tensorProductAdjunction_ulift_bool`:
  positive and nontrivial negative invertibility witnesses for mates of identity 2-squares.
- `PaperLib.CategoryTheory.Adjunction.rightAdjointUniq_ofNatIsoLeft`,
  `PaperLib.CategoryTheory.Adjunction.leftAdjointUniq_ofNatIsoRight`: identification of uniqueness
  isomorphisms of transported adjunctions with `CategoryTheory.conjugateIsoEquiv`.
- `PaperLib.CategoryTheory.Adjunction.conjugateEquiv_id_comp_counit`,
  `PaperLib.CategoryTheory.Adjunction.conjugateEquiv_comp_id_unit`,
  `PaperLib.CategoryTheory.Adjunction.Triple.conjugateEquiv_counit`,
  `PaperLib.CategoryTheory.Adjunction.Triple.conjugateEquiv_unit`: conjugate unit and counit
  relations in an adjoint triple.
- `PaperLib.CategoryTheory.Adjunction.map_conjugateEquiv_comp_counit_app`,
  `PaperLib.CategoryTheory.Adjunction.whiskerRight_conjugateEquiv_comp_counit`,
  `PaperLib.CategoryTheory.Adjunction.map_conjugateIsoEquiv_inv_comp_mateEquiv_comp_counit_app`,
  `PaperLib.CategoryTheory.Adjunction.inv_mateEquiv_comp_map_conjugateEquiv_comp_counit_app`:
  mate–counit interchange identities and isomorphism factorizations.

## References

- G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Lecture Notes in Mathematics
  **420** (1974), 75–103, DOI: `10.1007/bfb0063101`.
- E. Riehl, *Categorical Homotopy Theory*, New Mathematical Monographs **24**, Cambridge University
  Press, 2014, DOI: `10.1017/cbo9781107261457`.
- F. Borceux, *Handbook of Categorical Algebra*, Vol. 1, Cambridge University Press, 1994,
  DOI: `10.1017/cbo9780511525858`.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.Category _root_.CategoryTheory.TwoSquare

section MateIdentitySquares

variable {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}

/-- Taking the mate of the horizontal identity 2-square `TwoSquare.hId L` across `(adj, adj)`
yields the vertical identity 2-square `TwoSquare.vId R`. -/
theorem TwoSquare.mateEquiv_hId (adj : L ⊣ R) :
    mateEquiv adj adj (hId L) = vId R := by
  ext Y
  dsimp [mateEquiv]
  simp

/-- Inverse mate of the vertical identity 2-square `TwoSquare.vId R` across `(adj, adj)` recovers
`TwoSquare.hId L`. -/
theorem TwoSquare.mateEquiv_symm_vId (adj : L ⊣ R) :
    (mateEquiv adj adj).symm (vId R) = hId L := by
  rw [Equiv.symm_apply_eq, TwoSquare.mateEquiv_hId]

/-- The unit `TwoSquare` of an adjunction `L ⊣ R`, obtained as the mate of the identity
2-square `TwoSquare.mk (𝟭 C) (𝟭 C) L L (𝟙 (𝟭 C ⋙ L))` across `(Adjunction.id, adj)`. -/
def TwoSquare.unitSquare (adj : L ⊣ R) : TwoSquare (𝟭 C) L (𝟭 C) R :=
  mateEquiv Adjunction.id adj (TwoSquare.mk (𝟭 C) (𝟭 C) L L (𝟙 (𝟭 C ⋙ L)))

/-- The counit `TwoSquare` of an adjunction `L ⊣ R`, obtained as the mate of the identity
2-square `TwoSquare.mk L L (𝟭 D) (𝟭 D) (𝟙 (L ⋙ 𝟭 D))` across `(adj, Adjunction.id)`. -/
def TwoSquare.counitSquare (adj : L ⊣ R) : TwoSquare R (𝟭 D) L (𝟭 D) :=
  mateEquiv adj Adjunction.id (TwoSquare.mk L L (𝟭 D) (𝟭 D) (𝟙 (L ⋙ 𝟭 D)))

/-- Explicit formula for `TwoSquare.unitSquare` as a mate across `(Adjunction.id, adj)`. -/
lemma TwoSquare.unitSquare_def (adj : L ⊣ R) :
    TwoSquare.unitSquare adj =
      mateEquiv Adjunction.id adj (TwoSquare.mk (𝟭 C) (𝟭 C) L L (𝟙 (𝟭 C ⋙ L))) := by
  rfl

/-- Explicit formula for `TwoSquare.counitSquare` as a mate across `(adj, Adjunction.id)`. -/
lemma TwoSquare.counitSquare_def (adj : L ⊣ R) :
    TwoSquare.counitSquare adj =
      mateEquiv adj Adjunction.id (TwoSquare.mk L L (𝟭 D) (𝟭 D) (𝟙 (L ⋙ 𝟭 D))) := by
  rfl

/-- Componentwise evaluation of `TwoSquare.unitSquare adj` at `X : C` recovers `adj.unit.app X`. -/
@[simp, grind =]
lemma TwoSquare.unitSquare_app (adj : L ⊣ R) (X : C) :
    dsimp% (TwoSquare.unitSquare adj).app X = adj.unit.app X := by
  simp [TwoSquare.unitSquare, mateEquiv_apply]

/-- Componentwise evaluation of `TwoSquare.counitSquare adj` at `Y : D` recovers
`adj.counit.app Y`. -/
@[simp, grind =]
lemma TwoSquare.counitSquare_app (adj : L ⊣ R) (Y : D) :
    dsimp% (TwoSquare.counitSquare adj).app Y = adj.counit.app Y := by
  simp [TwoSquare.counitSquare, mateEquiv_apply]

/-- Vertical composition of `TwoSquare.unitSquare adj` and `TwoSquare.counitSquare adj` equals the
mate across `(Adjunction.id, Adjunction.id)` of the horizontal pasting of the two identity
2-squares on `L`, via `mateEquiv_vcomp`. -/
theorem TwoSquare.unitSquare_vComp_counitSquare_eq_mateEquiv (adj : L ⊣ R) :
    TwoSquare.unitSquare adj ≫ᵥ TwoSquare.counitSquare adj =
      mateEquiv Adjunction.id Adjunction.id
        (TwoSquare.mk (𝟭 C) (𝟭 C) L L (𝟙 (𝟭 C ⋙ L)) ≫ₕ
          TwoSquare.mk L L (𝟭 D) (𝟭 D) (𝟙 (L ⋙ 𝟭 D))) :=
  (mateEquiv_vcomp Adjunction.id adj Adjunction.id
    (TwoSquare.mk (𝟭 C) (𝟭 C) L L (𝟙 (𝟭 C ⋙ L)))
    (TwoSquare.mk L L (𝟭 D) (𝟭 D) (𝟙 (L ⋙ 𝟭 D)))).symm

/-- Vertical composition of `TwoSquare.unitSquare adj` and `TwoSquare.counitSquare adj` equals the
horizontal pasting of the two identity 2-squares on `L`, normalized via
`CategoryTheory.mateEquiv_adjunction_id`. -/
theorem TwoSquare.unitSquare_vComp_counitSquare (adj : L ⊣ R) :
    TwoSquare.unitSquare adj ≫ᵥ TwoSquare.counitSquare adj =
      TwoSquare.mk (𝟭 C) (𝟭 C) L L (𝟙 (𝟭 C ⋙ L)) ≫ₕ
        TwoSquare.mk L L (𝟭 D) (𝟭 D) (𝟙 (L ⋙ 𝟭 D)) := by
  rw [TwoSquare.unitSquare_vComp_counitSquare_eq_mateEquiv, mateEquiv_adjunction_id]

/-- Componentwise evaluation of `TwoSquare.unitSquare adj ≫ᵥ TwoSquare.counitSquare adj` at any
object `X : C` equals `𝟙 (L.obj X)`, recovering the left triangle identity for `adj : L ⊣ R`. -/
lemma TwoSquare.unitSquare_vComp_counitSquare_app (adj : L ⊣ R) (X : C) :
    dsimp% (TwoSquare.unitSquare adj ≫ᵥ TwoSquare.counitSquare adj).app X =
      𝟙 (L.obj X) := by
  rw [TwoSquare.unitSquare_vComp_counitSquare]
  simp

/-- Horizontal composition of `TwoSquare.counitSquare adj` and `TwoSquare.unitSquare adj` equals
the mate across `(Adjunction.id.comp adj, adj.comp Adjunction.id)` of the vertical pasting of the
two identity 2-squares on `L`, via `mateEquiv_hcomp`. -/
theorem TwoSquare.counitSquare_hComp_unitSquare (adj : L ⊣ R) :
    TwoSquare.counitSquare adj ≫ₕ TwoSquare.unitSquare adj =
      mateEquiv (Adjunction.id.comp adj) (adj.comp Adjunction.id)
        (TwoSquare.mk (𝟭 C) (𝟭 C) L L (𝟙 (𝟭 C ⋙ L)) ≫ᵥ
          TwoSquare.mk L L (𝟭 D) (𝟭 D) (𝟙 (L ⋙ 𝟭 D))) :=
  (mateEquiv_hcomp Adjunction.id adj adj Adjunction.id
    (TwoSquare.mk (𝟭 C) (𝟭 C) L L (𝟙 (𝟭 C ⋙ L)))
    (TwoSquare.mk L L (𝟭 D) (𝟭 D) (𝟙 (L ⋙ 𝟭 D)))).symm

/-- Componentwise evaluation of `TwoSquare.counitSquare adj ≫ₕ TwoSquare.unitSquare adj` at any
object `Y : D` equals `𝟙 (R.obj Y)`, recovering the right triangle identity for `adj : L ⊣ R`. -/
lemma TwoSquare.counitSquare_hComp_unitSquare_app (adj : L ⊣ R) (Y : D) :
    dsimp% (TwoSquare.counitSquare adj ≫ₕ TwoSquare.unitSquare adj).app Y = 𝟙 (R.obj Y) := by
  rw [TwoSquare.counitSquare_hComp_unitSquare]
  simp [mateEquiv_apply, Adjunction.right_triangle_components]

/-- Self-conjugate fixed-point criterion: for `adj : L ⊣ R`, a natural endomorphism `α : L ⟶ L`
has conjugate `𝟙 R` if and only if `α = 𝟙 L`. -/
@[simp, grind =]
theorem conjugateEquiv_eq_id_iff (adj : L ⊣ R) (α : L ⟶ L) :
    conjugateEquiv adj adj α = 𝟙 R ↔ α = 𝟙 L := by
  rw [← conjugateEquiv_id adj, (conjugateEquiv adj adj).apply_eq_iff_eq]

/-- Dual self-conjugate fixed-point criterion: for `adj : L ⊣ R`, a natural endomorphism
`β : R ⟶ R` has inverse conjugate `𝟙 L` if and only if `β = 𝟙 R`. -/
@[simp, grind =]
theorem conjugateEquiv_symm_eq_id_iff (adj : L ⊣ R) (β : R ⟶ R) :
    (conjugateEquiv adj adj).symm β = 𝟙 L ↔ β = 𝟙 R := by
  rw [← conjugateEquiv_symm_id adj, (conjugateEquiv adj adj).symm.apply_eq_iff_eq]

end MateIdentitySquares

section MateNonInvertibilityWitness

/- Explicit universe `u` ensures `ULift.{u} Bool` lives in the Cartesian closed category
`Type u`. -/
universe u

/-- Positive invertibility witness: for any category `C`, the unit 2-square
`TwoSquare.unitSquare (Adjunction.id (C := C))` (the mate of the identity 2-square on `𝟭 C`) is a
natural isomorphism. -/
theorem TwoSquare.isIso_unitSquare_id (C : Type*) [Category* C] :
    IsIso (TwoSquare.unitSquare (Adjunction.id (C := C))) := by
  have hApp : ∀ X : C, IsIso ((TwoSquare.unitSquare (Adjunction.id (C := C))).app X) := by
    intro X
    rw [TwoSquare.unitSquare_app]
    dsimp [Adjunction.id]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

namespace TwoSquare

/-- Instance form of `TwoSquare.isIso_unitSquare_id`: the unit 2-square of `Adjunction.id` on any
category `C` is an isomorphism. -/
instance instIsIsoUnitSquareId (C : Type*) [Category* C] :
    IsIso (TwoSquare.unitSquare (Adjunction.id (C := C))) :=
  TwoSquare.isIso_unitSquare_id C

end TwoSquare

/-- Negative invertibility witness on a nontrivial object (`ULift.{u} Bool` in `Type u`): the
identity 2-square on `MonoidalCategory.tensorLeft (ULift.{u} Bool)` is a natural isomorphism,
whereas its mate `TwoSquare.unitSquare (Types.tensorProductAdjunction (ULift.{u} Bool))` is not a
natural isomorphism because `ULift.{u} Bool → ULift.{u} Bool` admits non-constant endomorphisms. -/
theorem TwoSquare.not_isIso_unitSquare_tensorProductAdjunction_ulift_bool :
    ¬ IsIso (TwoSquare.unitSquare (Types.tensorProductAdjunction (ULift.{u} Bool))) := by
  intro hIso
  have hApp : IsIso ((TwoSquare.unitSquare
      (Types.tensorProductAdjunction (ULift.{u} Bool))).app (ULift.{u} Bool)) :=
    NatIso.isIso_app_of_isIso _ (ULift.{u} Bool)
  rw [TwoSquare.unitSquare_app] at hApp
  let η := (Types.tensorProductAdjunction (ULift.{u} Bool)).unit.app (ULift.{u} Bool)
  have hBij : Function.Bijective η := (isIso_iff_bijective η).mp hApp
  let g : (MonoidalCategory.tensorLeft (ULift.{u} Bool) ⋙
      coyoneda.obj (Opposite.op (ULift.{u} Bool))).obj (ULift.{u} Bool) :=
    ↾fun b : ULift.{u} Bool ↦ (b, ULift.up (!b.down))
  obtain ⟨x, hx⟩ := hBij.2 g
  have htrue := congrArg (fun k ↦ ((k.hom (ULift.up true)).2).down) hx
  have hfalse := congrArg (fun k ↦ ((k.hom (ULift.up false)).2).down) hx
  dsimp [η, g, Types.tensorProductAdjunction] at htrue hfalse
  cases hxdown : x.down <;> simp_all

end MateNonInvertibilityWitness

section AdjointUniqConjugates

variable {C D : Type*} [Category* C] [Category* D]

/-- Transporting `adj₂ : F' ⊣ G'` along `e : F' ≅ F` on the left and taking the right-adjoint
uniqueness isomorphism with `adj₁ : F ⊣ G` yields `conjugateIsoEquiv adj₁ adj₂ e : G ≅ G'`. -/
theorem Adjunction.rightAdjointUniq_ofNatIsoLeft
    {F F' : C ⥤ D} {G G' : D ⥤ C} (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G') (e : F' ≅ F) :
    Adjunction.rightAdjointUniq adj₁ (adj₂.ofNatIsoLeft e) = conjugateIsoEquiv adj₁ adj₂ e := by
  ext U
  apply (adj₂.homEquiv _ _).symm.injective
  simp [Adjunction.rightAdjointUniq]

/-- Transporting `adj₂ : F' ⊣ G'` along `e : G' ≅ G` on the right and taking the left-adjoint
uniqueness isomorphism with `adj₁ : F ⊣ G` yields
`(conjugateIsoEquiv adj₂ adj₁).symm e : F ≅ F'`. -/
theorem Adjunction.leftAdjointUniq_ofNatIsoRight
    {F F' : C ⥤ D} {G G' : D ⥤ C} (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G') (e : G' ≅ G) :
    Adjunction.leftAdjointUniq adj₁ (adj₂.ofNatIsoRight e) =
      (conjugateIsoEquiv adj₂ adj₁).symm e := by
  ext X
  apply (adj₁.homEquiv _ _).injective
  simp [Adjunction.leftAdjointUniq]

end AdjointUniqConjugates

section AdjointTripleConjugates

variable {C D : Type*} [Category* C] [Category* D] {L R : C ⥤ D} {U : D ⥤ C}

/-- In an adjoint triple `L ⊣ U ⊣ R` (`adj₁ : L ⊣ U`, `adj₂ : U ⊣ R`), the counit
`adj₁.counit : U ⋙ L ⟶ 𝟭 D` and the unit `adj₂.unit : 𝟭 D ⟶ U ⋙ R` are conjugates under
`conjugateEquiv Adjunction.id (adj₂.comp adj₁)`. -/
@[simp, grind =]
theorem Adjunction.conjugateEquiv_id_comp_counit (adj₁ : L ⊣ U) (adj₂ : U ⊣ R) :
    conjugateEquiv Adjunction.id (adj₂.comp adj₁) adj₁.counit = adj₂.unit := by
  ext Y
  simp only [Functor.id_obj, Functor.comp_obj, conjugateEquiv_apply_app, Adjunction.comp_unit_app,
    Functor.comp_map, Adjunction.id_counit, NatTrans.id_app]
  simp [← R.map_comp]

/-- Inverse form: in an adjoint triple `L ⊣ U ⊣ R`,
`(conjugateEquiv Adjunction.id (adj₂.comp adj₁)).symm` carries `adj₂.unit` to `adj₁.counit`. -/
@[simp, grind =]
theorem Adjunction.conjugateEquiv_id_comp_symm_unit (adj₁ : L ⊣ U) (adj₂ : U ⊣ R) :
    (conjugateEquiv Adjunction.id (adj₂.comp adj₁)).symm adj₂.unit = adj₁.counit := by
  rw [Equiv.symm_apply_eq, Adjunction.conjugateEquiv_id_comp_counit]

/-- Dual adjoint-triple conjugate identity: in `L ⊣ U ⊣ R`,
`conjugateEquiv (adj₁.comp adj₂) Adjunction.id` carries `adj₁.unit` to `adj₂.counit`. -/
@[simp, grind =]
theorem Adjunction.conjugateEquiv_comp_id_unit (adj₁ : L ⊣ U) (adj₂ : U ⊣ R) :
    conjugateEquiv (adj₁.comp adj₂) Adjunction.id adj₁.unit = adj₂.counit := by
  ext X
  simp only [Functor.comp_obj, Functor.id_obj, conjugateEquiv_adjunction_id,
    Adjunction.comp_counit_app, ← assoc, adj₁.right_triangle_components, id_comp]

/-- Inverse dual form: in `L ⊣ U ⊣ R`, `(conjugateEquiv (adj₁.comp adj₂) Adjunction.id).symm`
carries `adj₂.counit` to `adj₁.unit`. -/
@[simp, grind =]
theorem Adjunction.conjugateEquiv_comp_id_symm_counit (adj₁ : L ⊣ U) (adj₂ : U ⊣ R) :
    (conjugateEquiv (adj₁.comp adj₂) Adjunction.id).symm adj₂.counit = adj₁.unit := by
  rw [Equiv.symm_apply_eq, Adjunction.conjugateEquiv_comp_id_unit]

/-- Bundled `Adjunction.Triple` form of `Adjunction.conjugateEquiv_id_comp_counit`: in an adjoint
triple `t : Adjunction.Triple L U R`, `conjugateEquiv Adjunction.id (t.adj₂.comp t.adj₁)` carries
`t.adj₁.counit` to `t.adj₂.unit`. -/
theorem Adjunction.Triple.conjugateEquiv_counit (t : Adjunction.Triple L U R) :
    conjugateEquiv Adjunction.id (t.adj₂.comp t.adj₁) t.adj₁.counit = t.adj₂.unit :=
  Adjunction.conjugateEquiv_id_comp_counit t.adj₁ t.adj₂

/-- Bundled `Adjunction.Triple` form of `Adjunction.conjugateEquiv_id_comp_symm_unit`: in an
adjoint triple `t : Adjunction.Triple L U R`,
`(conjugateEquiv Adjunction.id (t.adj₂.comp t.adj₁)).symm` carries `t.adj₂.unit` to
`t.adj₁.counit`. -/
theorem Adjunction.Triple.conjugateEquiv_symm_unit (t : Adjunction.Triple L U R) :
    (conjugateEquiv Adjunction.id (t.adj₂.comp t.adj₁)).symm t.adj₂.unit = t.adj₁.counit :=
  Adjunction.conjugateEquiv_id_comp_symm_unit t.adj₁ t.adj₂

/-- Bundled `Adjunction.Triple` form of `Adjunction.conjugateEquiv_comp_id_unit`: in an adjoint
triple `t : Adjunction.Triple L U R`, `conjugateEquiv (t.adj₁.comp t.adj₂) Adjunction.id` carries
`t.adj₁.unit` to `t.adj₂.counit`. -/
theorem Adjunction.Triple.conjugateEquiv_unit (t : Adjunction.Triple L U R) :
    conjugateEquiv (t.adj₁.comp t.adj₂) Adjunction.id t.adj₁.unit = t.adj₂.counit :=
  Adjunction.conjugateEquiv_comp_id_unit t.adj₁ t.adj₂

/-- Bundled `Adjunction.Triple` form of `Adjunction.conjugateEquiv_comp_id_symm_counit`: in an
adjoint triple `t : Adjunction.Triple L U R`,
`(conjugateEquiv (t.adj₁.comp t.adj₂) Adjunction.id).symm` carries `t.adj₂.counit` to
`t.adj₁.unit`. -/
theorem Adjunction.Triple.conjugateEquiv_symm_counit (t : Adjunction.Triple L U R) :
    (conjugateEquiv (t.adj₁.comp t.adj₂) Adjunction.id).symm t.adj₂.counit = t.adj₁.unit :=
  Adjunction.conjugateEquiv_comp_id_symm_counit t.adj₁ t.adj₂

end AdjointTripleConjugates

section MateCounitInterchange

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {U₁ : C ⥤ A} {R₁ : A ⥤ C} {U₂ : D ⥤ B} {R₂ : B ⥤ D}
  {M₁ : B ⥤ A} {G₁ : A ⥤ B} {M₂ : D ⥤ C} {G₂ : C ⥤ D}

/-- Given horizontal adjunctions `M₁ ⊣ G₁` and `M₂ ⊣ G₂`, vertical adjunctions `U₁ ⊣ R₁` and
`U₂ ⊣ R₂`, and a natural transformation `β : M₂ ⋙ U₁ ⟶ U₂ ⋙ M₁`, the conjugate natural
transformation `conjugateEquiv (adjU₂.comp adjM₁) (adjM₂.comp adjU₁) β : G₁ ⋙ R₂ ⟶ R₁ ⋙ G₂` and
the mate `mateEquiv adjU₂ adjU₁ (TwoSquare.mk M₂ U₂ U₁ M₁ β) : R₂ ⋙ M₂ ⟶ M₁ ⋙ R₁` intertwine the
counits of `M₁ ⊣ G₁` and `M₂ ⊣ G₂`. -/
@[reassoc]
theorem Adjunction.map_conjugateEquiv_comp_counit_app
    (adjM₁ : M₁ ⊣ G₁) (adjM₂ : M₂ ⊣ G₂) (adjU₁ : U₁ ⊣ R₁) (adjU₂ : U₂ ⊣ R₂)
    (β : M₂ ⋙ U₁ ⟶ U₂ ⋙ M₁) (X : A) :
    M₂.map ((conjugateEquiv (adjU₂.comp adjM₁) (adjM₂.comp adjU₁) β).app X) ≫
        adjM₂.counit.app (R₁.obj X) =
      (mateEquiv adjU₂ adjU₁ (TwoSquare.mk M₂ U₂ U₁ M₁ β)).app (G₁.obj X) ≫
        R₁.map (adjM₁.counit.app X) := by
  rw [← iterated_mateEquiv_conjugateEquiv adjU₂ adjU₁ adjM₂ adjM₁
    (TwoSquare.mk M₂ U₂ U₁ M₁ β)]
  exact mateEquiv_counit adjM₁ adjM₂
    (mateEquiv adjU₂ adjU₁ (TwoSquare.mk M₂ U₂ U₁ M₁ β)) X

/-- Whiskered natural-transformation form of `Adjunction.map_conjugateEquiv_comp_counit_app`:
pasting the conjugate `G₁ ⋙ R₂ ⟶ R₁ ⋙ G₂` and the mate `R₂ ⋙ M₂ ⟶ M₁ ⋙ R₁` with the counits of
`M₂ ⊣ G₂` and `M₁ ⊣ G₁` commutes. -/
theorem Adjunction.whiskerRight_conjugateEquiv_comp_counit
    (adjM₁ : M₁ ⊣ G₁) (adjM₂ : M₂ ⊣ G₂) (adjU₁ : U₁ ⊣ R₁) (adjU₂ : U₂ ⊣ R₂)
    (β : M₂ ⋙ U₁ ⟶ U₂ ⋙ M₁) :
    Functor.whiskerRight (conjugateEquiv (adjU₂.comp adjM₁) (adjM₂.comp adjU₁) β) M₂ ≫
        (Functor.associator R₁ G₂ M₂).hom ≫ Functor.whiskerLeft R₁ adjM₂.counit ≫
        (Functor.rightUnitor R₁).hom =
      (Functor.associator G₁ R₂ M₂).hom ≫
        Functor.whiskerLeft G₁ (mateEquiv adjU₂ adjU₁ (TwoSquare.mk M₂ U₂ U₁ M₁ β)) ≫
        (Functor.associator G₁ M₁ R₁).inv ≫
        Functor.whiskerRight adjM₁.counit R₁ ≫ (Functor.leftUnitor R₁).hom := by
  ext X
  simp only [Functor.comp_obj, Functor.id_obj, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app, Functor.leftUnitor_hom_app, id_comp, comp_id]
  exact Adjunction.map_conjugateEquiv_comp_counit_app adjM₁ adjM₂ adjU₁ adjU₂ β X

/-- When `β : M₂ ⋙ U₁ ≅ U₂ ⋙ M₁` is a natural isomorphism, `adjM₂.counit` at `R₁.obj X` factors
through the inverse conjugate `(conjugateIsoEquiv (adjU₂.comp adjM₁) (adjM₂.comp adjU₁) β).inv`
followed by the mate of `β.hom` and `R₁.map (adjM₁.counit.app X)`. -/
@[reassoc]
theorem Adjunction.map_conjugateIsoEquiv_inv_comp_mateEquiv_comp_counit_app
    (adjM₁ : M₁ ⊣ G₁) (adjM₂ : M₂ ⊣ G₂) (adjU₁ : U₁ ⊣ R₁) (adjU₂ : U₂ ⊣ R₂)
    (β : M₂ ⋙ U₁ ≅ U₂ ⋙ M₁) (X : A) :
    M₂.map (((conjugateIsoEquiv (adjU₂.comp adjM₁) (adjM₂.comp adjU₁) β).inv).app X) ≫
        (mateEquiv adjU₂ adjU₁ (TwoSquare.mk M₂ U₂ U₁ M₁ β.hom)).app (G₁.obj X) ≫
        R₁.map (adjM₁.counit.app X) =
      adjM₂.counit.app (R₁.obj X) := by
  rw [← Adjunction.map_conjugateEquiv_comp_counit_app adjM₁ adjM₂ adjU₁ adjU₂ β.hom X,
    ← conjugateIsoEquiv_apply_hom, ← assoc, ← M₂.map_comp, Iso.inv_hom_id_app, M₂.map_id, id_comp]

/-- Dual isomorphism form: when the mate of `β : M₂ ⋙ U₁ ⟶ U₂ ⋙ M₁` is a natural isomorphism,
`R₁.map (adjM₁.counit.app X)` factors through the inverse mate at `G₁.obj X` followed by the
conjugate of `β` and `adjM₂.counit.app (R₁.obj X)`. -/
@[reassoc]
theorem Adjunction.inv_mateEquiv_comp_map_conjugateEquiv_comp_counit_app
    (adjM₁ : M₁ ⊣ G₁) (adjM₂ : M₂ ⊣ G₂) (adjU₁ : U₁ ⊣ R₁) (adjU₂ : U₂ ⊣ R₂)
    (β : M₂ ⋙ U₁ ⟶ U₂ ⋙ M₁)
    [IsIso (mateEquiv adjU₂ adjU₁ (TwoSquare.mk M₂ U₂ U₁ M₁ β))] (X : A) :
    (inv (mateEquiv adjU₂ adjU₁ (TwoSquare.mk M₂ U₂ U₁ M₁ β))).app (G₁.obj X) ≫
        M₂.map ((conjugateEquiv (adjU₂.comp adjM₁) (adjM₂.comp adjU₁) β).app X) ≫
        adjM₂.counit.app (R₁.obj X) =
      R₁.map (adjM₁.counit.app X) := by
  rw [Adjunction.map_conjugateEquiv_comp_counit_app adjM₁ adjM₂ adjU₁ adjU₂ β X, ← assoc,
    ← NatTrans.comp_app, IsIso.inv_hom_id, NatTrans.id_app, id_comp]

end MateCounitInterchange

end PaperLib.CategoryTheory
