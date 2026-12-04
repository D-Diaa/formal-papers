module

public import PaperLib.CategoryTheory.MorphismProperty.OrthogonalFactorization
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Strict Factorization Systems on Categories

This module develops strict factorization systems `(E, M)` on arbitrary categories in the sense of
Grandis and Tholen (2006), where `E` and `M` are wide subcategories (`IsMultiplicative`) and every
morphism `f : X ⟶ Y` admits a strictly unique decomposition `f = e ≫ m` with `e ∈ E` and `m ∈ M`
(unique on the nose in the intermediate object and factor morphisms, not merely up to isomorphism):

1. **Strict factorization data and `IsStrictFactorization` (`StrictFactorizationStruct`,
   `IsStrictFactorization`)**:
   packages decompositions `X -e-> mid -m-> Y` with `E e`, `M m`, and `e ≫ m = f`, defines
   `IsStrictFactorization E M` via multiplicativity together with `Nonempty` and `Subsingleton`
   on `StrictFactorizationStruct E M f` for every morphism `f`, and provides canonical extraction
   operations `factorMid`, `factorLeft`, and `factorRight`.
2. **Structural properties and dualities (`eq_eqToHom_of_mem_both`, `IsStrictFactorization.op`,
   `isStrictFactorization_op_iff`)**:
   proves that the intersection `E ⊓ M` consists strictly of `eqToHom` endomorphisms (so `E` and
   `M` contain no non-identity common automorphisms) and establishes opposite-category duality
   `IsStrictFactorization E M ↔ IsStrictFactorization M.op E.op`.
3. **Cartesian product model and separation from orthogonal factorization systems
   (`prodLeftId`, `prodRightId`, `instIsStrictFactorizationProd`,
   `exists_orthogonal_not_strict`)**:
   constructs the canonical nontrivial strict factorization system on `A × B` decomposing
   `(f, g) : (a₁, b₁) ⟶ (a₂, b₂)` through `(a₂, b₁)` as `(f, 𝟙 b₁) ≫ (𝟙 a₂, g)`, and proves that
   `(isomorphisms (Type 0), ⊤)` separates orthogonal from strict factorization systems via
   `Equiv.swap false true` on `Bool`.

## Main declarations

* `CategoryTheory.MorphismProperty.StrictFactorizationStruct`,
  `CategoryTheory.MorphismProperty.IsStrictFactorization`,
  `CategoryTheory.MorphismProperty.isStrictFactorization_iff`: strict factorization systems.
* `CategoryTheory.MorphismProperty.factorMid`, `CategoryTheory.MorphismProperty.factorLeft`,
  `CategoryTheory.MorphismProperty.factorRight`: canonical object and factor morphisms of a strict
  factorization system.
* `CategoryTheory.MorphismProperty.IsStrictFactorization.eq_eqToHom_of_mem_both`,
  `CategoryTheory.MorphismProperty.isStrictFactorization_op_iff`: triviality of `E ⊓ M` and
  opposite duality.
* `CategoryTheory.MorphismProperty.prodLeftId`, `CategoryTheory.MorphismProperty.prodRightId`,
  `CategoryTheory.MorphismProperty.instIsStrictFactorizationProd`,
  `CategoryTheory.MorphismProperty.exists_nontrivial_isStrictFactorization`,
  `CategoryTheory.MorphismProperty.exists_orthogonal_not_strict`: product-category strict
  factorization system and separation from orthogonal factorization systems.
-/

@[expose] public section

namespace CategoryTheory.MorphismProperty

open Category Opposite

universe v₁ v₂ v u₁ u₂ u

section StrictFactorization

variable {C : Type u} [Category.{v} C]

/-- Strict `(E, M)`-factorization datum for a morphism `f : X ⟶ Y` in `C`, consisting of an
intermediate object `mid`, a left factor `e : X ⟶ mid` in `E`, and a right factor `m : mid ⟶ Y`
in `M` with `e ≫ m = f`. -/
structure StrictFactorizationStruct (E M : MorphismProperty C) {X Y : C} (f : X ⟶ Y) where
  /-- Intermediate object of the factorization. -/
  mid : C
  /-- Left factor `X ⟶ mid`. -/
  e : X ⟶ mid
  /-- Right factor `mid ⟶ Y`. -/
  m : mid ⟶ Y
  /-- Membership of `e` in `E`. -/
  he : E e
  /-- Membership of `m` in `M`. -/
  hm : M m
  /-- Exact factorization `e ≫ m = f`. -/
  fac : e ≫ m = f

namespace StrictFactorizationStruct

/-- Extensionality criterion for `StrictFactorizationStruct`: two strict factorizations of `f` are
equal if and only if their intermediate objects are equal and their factors match along
`eqToHom`. -/
theorem ext_iff {E M : MorphismProperty C} {X Y : C} {f : X ⟶ Y}
    (s₁ s₂ : StrictFactorizationStruct E M f) :
    s₁ = s₂ ↔ ∃ h : s₁.mid = s₂.mid, s₁.e ≫ eqToHom h = s₂.e ∧ eqToHom h ≫ s₂.m = s₁.m := by
  constructor
  · rintro rfl
    exact ⟨rfl, Category.comp_id _, Category.id_comp _⟩
  · rintro ⟨h, he, hm⟩
    rcases s₁ with ⟨mid₁, e₁, m₁, he₁, hm₁, fac₁⟩
    rcases s₂ with ⟨mid₂, e₂, m₂, he₂, hm₂, fac₂⟩
    dsimp at h he hm
    cases h
    rw [eqToHom_refl, Category.comp_id] at he
    rw [eqToHom_refl, Category.id_comp] at hm
    subst he hm
    rfl

end StrictFactorizationStruct

/-- Two morphism properties `(E, M)` on `C` form a *strict factorization system* (Grandis–Tholen)
if both `E` and `M` are wide subcategories (`IsMultiplicative`, containing all identities and
closed under composition) and every morphism `f : X ⟶ Y` admits a unique
`StrictFactorizationStruct E M f`. -/
class IsStrictFactorization (E M : MorphismProperty C) : Prop where
  /-- `E` contains all identities and is closed under composition. -/
  isMultiplicative_left : E.IsMultiplicative := by infer_instance
  /-- `M` contains all identities and is closed under composition. -/
  isMultiplicative_right : M.IsMultiplicative := by infer_instance
  /-- Every morphism admits at least one `(E, M)`-factorization. -/
  nonempty_struct {X Y : C} (f : X ⟶ Y) : Nonempty (StrictFactorizationStruct E M f)
  /-- Strict `(E, M)`-factorizations of any morphism `f` are strictly unique. -/
  subsingleton_struct {X Y : C} (f : X ⟶ Y) : Subsingleton (StrictFactorizationStruct E M f)

@[simp]
lemma isStrictFactorization_iff (E M : MorphismProperty C) :
    IsStrictFactorization E M ↔
      E.IsMultiplicative ∧ M.IsMultiplicative ∧
      (∀ {X Y : C} (f : X ⟶ Y), Nonempty (StrictFactorizationStruct E M f)) ∧
      (∀ {X Y : C} (f : X ⟶ Y), Subsingleton (StrictFactorizationStruct E M f)) :=
  ⟨fun h ↦ ⟨h.1, h.2, fun f ↦ h.3 f, fun f ↦ h.4 f⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

namespace IsStrictFactorization

attribute [instance] isMultiplicative_left isMultiplicative_right subsingleton_struct

end IsStrictFactorization

/-- Unique `(E, M)`-factorization datum for `f : X ⟶ Y`. -/
noncomputable def factorStruct (E M : MorphismProperty C) [IsStrictFactorization E M]
    {X Y : C} (f : X ⟶ Y) : StrictFactorizationStruct E M f :=
  Classical.choice (IsStrictFactorization.nonempty_struct (E := E) (M := M) f)

/-- Intermediate object of the unique `(E, M)`-factorization of `f`. -/
noncomputable def factorMid (E M : MorphismProperty C) [IsStrictFactorization E M]
    {X Y : C} (f : X ⟶ Y) : C :=
  (factorStruct E M f).mid

/-- Left factor `X ⟶ factorMid E M f` of the unique `(E, M)`-factorization of `f`. -/
noncomputable def factorLeft (E M : MorphismProperty C) [IsStrictFactorization E M]
    {X Y : C} (f : X ⟶ Y) : X ⟶ factorMid E M f :=
  (factorStruct E M f).e

/-- Right factor `factorMid E M f ⟶ Y` of the unique `(E, M)`-factorization of `f`. -/
noncomputable def factorRight (E M : MorphismProperty C) [IsStrictFactorization E M]
    {X Y : C} (f : X ⟶ Y) : factorMid E M f ⟶ Y :=
  (factorStruct E M f).m

@[simp]
lemma factorLeft_comp_factorRight (E M : MorphismProperty C) [IsStrictFactorization E M]
    {X Y : C} (f : X ⟶ Y) : factorLeft E M f ≫ factorRight E M f = f :=
  (factorStruct E M f).fac

lemma factorLeft_mem (E M : MorphismProperty C) [IsStrictFactorization E M]
    {X Y : C} (f : X ⟶ Y) : E (factorLeft E M f) :=
  (factorStruct E M f).he

lemma factorRight_mem (E M : MorphismProperty C) [IsStrictFactorization E M]
    {X Y : C} (f : X ⟶ Y) : M (factorRight E M f) :=
  (factorStruct E M f).hm

namespace IsStrictFactorization

/-- In a strict factorization system `(E, M)`, any morphism `f : X ⟶ Y` belonging to both `E` and
`M` forces `X = Y` and `f = eqToHom h`. -/
theorem eq_eqToHom_of_mem_both {E M : MorphismProperty C} [IsStrictFactorization E M]
    {X Y : C} {f : X ⟶ Y} (he : E f) (hm : M f) :
    ∃ h : X = Y, f = eqToHom h := by
  let s₁ : StrictFactorizationStruct E M f :=
    ⟨Y, f, 𝟙 Y, he, M.id_mem Y, Category.comp_id f⟩
  let s₂ : StrictFactorizationStruct E M f :=
    ⟨X, 𝟙 X, f, E.id_mem X, hm, Category.id_comp f⟩
  have hsub : s₂ = s₁ := Subsingleton.elim s₂ s₁
  rcases (StrictFactorizationStruct.ext_iff s₂ s₁).mp hsub with ⟨hXY, hleft, _⟩
  dsimp [s₁, s₂] at hXY hleft
  rw [Category.id_comp] at hleft
  exact ⟨hXY, hleft.symm⟩

/-- Opposite-category duality: if `(E, M)` is a strict factorization system on `C`, then
`(M.op, E.op)` is a strict factorization system on `Cᵒᵖ`. -/
theorem op {E M : MorphismProperty C} (h : IsStrictFactorization E M) :
    IsStrictFactorization M.op E.op := by
  have _ := h
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · intro X Y f
    let s := factorStruct E M f.unop
    exact ⟨⟨Opposite.op s.mid, s.m.op, s.e.op, s.hm, s.he,
      Quiver.Hom.unop_inj s.fac⟩⟩
  · intro X Y f
    refine ⟨fun s₁ s₂ ↦ ?_⟩
    rcases s₁ with ⟨mid₁, e₁, m₁, he₁, hm₁, fac₁⟩
    rcases s₂ with ⟨mid₂, e₂, m₂, he₂, hm₂, fac₂⟩
    let t₁ : StrictFactorizationStruct E M f.unop :=
      ⟨Opposite.unop mid₁, m₁.unop, e₁.unop, hm₁, he₁, congrArg Quiver.Hom.unop fac₁⟩
    let t₂ : StrictFactorizationStruct E M f.unop :=
      ⟨Opposite.unop mid₂, m₂.unop, e₂.unop, hm₂, he₂, congrArg Quiver.Hom.unop fac₂⟩
    have ht : t₁ = t₂ := Subsingleton.elim t₁ t₂
    rcases (StrictFactorizationStruct.ext_iff t₁ t₂).mp ht with ⟨hmid, he, hm⟩
    dsimp [t₁, t₂] at hmid he hm
    have hop : mid₁ = mid₂ := Opposite.unop_injective hmid
    cases hop
    refine (StrictFactorizationStruct.ext_iff _ _).mpr ⟨rfl, ?_, ?_⟩
    · apply Quiver.Hom.unop_inj
      simpa using hm.symm
    · apply Quiver.Hom.unop_inj
      simpa using he.symm

/-- Un-oppositing a strict factorization system on `Cᵒᵖ`. -/
theorem unop {E M : MorphismProperty C} (h : IsStrictFactorization M.op E.op) :
    IsStrictFactorization E M := by
  have hE : E.IsMultiplicative :=
    { id_mem := fun X ↦ h.isMultiplicative_right.id_mem (Opposite.op X)
      comp_mem := fun f g hf hg ↦ h.isMultiplicative_right.comp_mem g.op f.op hg hf }
  have hM : M.IsMultiplicative :=
    { id_mem := fun X ↦ h.isMultiplicative_left.id_mem (Opposite.op X)
      comp_mem := fun f g hf hg ↦ h.isMultiplicative_left.comp_mem g.op f.op hg hf }
  refine ⟨hE, hM, ?_, ?_⟩
  · intro X Y f
    rcases h.nonempty_struct f.op with ⟨s⟩
    exact ⟨⟨Opposite.unop s.mid, s.m.unop, s.e.unop, s.hm, s.he, congrArg Quiver.Hom.unop s.fac⟩⟩
  · intro X Y f
    refine ⟨fun s₁ s₂ ↦ ?_⟩
    rcases s₁ with ⟨mid₁, e₁, m₁, he₁, hm₁, fac₁⟩
    rcases s₂ with ⟨mid₂, e₂, m₂, he₂, hm₂, fac₂⟩
    let t₁ : StrictFactorizationStruct M.op E.op f.op :=
      ⟨Opposite.op mid₁, m₁.op, e₁.op, hm₁, he₁, congrArg Quiver.Hom.op fac₁⟩
    let t₂ : StrictFactorizationStruct M.op E.op f.op :=
      ⟨Opposite.op mid₂, m₂.op, e₂.op, hm₂, he₂, congrArg Quiver.Hom.op fac₂⟩
    have ht : t₁ = t₂ := (h.subsingleton_struct f.op).elim t₁ t₂
    rcases (StrictFactorizationStruct.ext_iff t₁ t₂).mp ht with ⟨hmid, he, hm⟩
    dsimp [t₁, t₂] at hmid he hm
    have hunop : mid₁ = mid₂ := congrArg Opposite.unop hmid
    cases hunop
    refine (StrictFactorizationStruct.ext_iff _ _).mpr ⟨rfl, ?_, ?_⟩
    · simpa using congrArg Quiver.Hom.unop hm.symm
    · simpa using congrArg Quiver.Hom.unop he.symm

end IsStrictFactorization

/-- Opposite-category equivalence for strict factorization systems. -/
theorem isStrictFactorization_op_iff (E M : MorphismProperty C) :
    IsStrictFactorization M.op E.op ↔ IsStrictFactorization E M :=
  ⟨IsStrictFactorization.unop, IsStrictFactorization.op⟩

end StrictFactorization

/-! ### Cartesian Product Model and Separation from Orthogonal Factorization Systems -/

section ProductAndSeparation

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- Morphisms `(f, g) : (a₁, b₁) ⟶ (a₂, b₂)` in `A × B` whose second coordinate is `eqToHom` on
`b₁ = b₂`. -/
def prodRightId (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B] :
    MorphismProperty (A × B) :=
  fun X Y fg ↦ ∃ h : X.2 = Y.2, fg.2 = eqToHom h

/-- Morphisms `(f, g) : (a₁, b₁) ⟶ (a₂, b₂)` in `A × B` whose first coordinate is `eqToHom` on
`a₁ = a₂`. -/
def prodLeftId (A : Type u₁) [Category.{v₁} A] (B : Type u₂) [Category.{v₂} B] :
    MorphismProperty (A × B) :=
  fun X Y fg ↦ ∃ h : X.1 = Y.1, fg.1 = eqToHom h

@[simp]
lemma prodRightId_iff {X Y : A × B} (fg : X ⟶ Y) :
    prodRightId A B fg ↔ ∃ h : X.2 = Y.2, fg.2 = eqToHom h := Iff.rfl

@[simp]
lemma prodLeftId_iff {X Y : A × B} (fg : X ⟶ Y) :
    prodLeftId A B fg ↔ ∃ h : X.1 = Y.1, fg.1 = eqToHom h := Iff.rfl

instance instIsMultiplicativeProdRightId : (prodRightId A B).IsMultiplicative where
  id_mem X := ⟨rfl, rfl⟩
  comp_mem fg₁ fg₂ := by
    rintro ⟨h₁, e₁⟩ ⟨h₂, e₂⟩
    exact ⟨h₁.trans h₂, by dsimp; rw [e₁, e₂, eqToHom_trans]⟩

instance instIsMultiplicativeProdLeftId : (prodLeftId A B).IsMultiplicative where
  id_mem X := ⟨rfl, rfl⟩
  comp_mem fg₁ fg₂ := by
    rintro ⟨h₁, e₁⟩ ⟨h₂, e₂⟩
    exact ⟨h₁.trans h₂, by dsimp; rw [e₁, e₂, eqToHom_trans]⟩

/-- On any product category `A × B`, `(prodRightId A B, prodLeftId A B)` forms a strict
factorization system factoring `(f, g) : (a₁, b₁) ⟶ (a₂, b₂)` through `(a₂, b₁)` as
`(f, 𝟙 b₁) ≫ (𝟙 a₂, g)`. -/
instance instIsStrictFactorizationProd :
    IsStrictFactorization (prodRightId A B) (prodLeftId A B) where
  nonempty_struct {X Y} fg :=
    ⟨{ mid := (Y.1, X.2)
       e := (fg.1, 𝟙 X.2)
       m := (𝟙 Y.1, fg.2)
       he := ⟨rfl, rfl⟩
       hm := ⟨rfl, rfl⟩
       fac := Prod.ext (Category.comp_id fg.1) (Category.id_comp fg.2) }⟩
  subsingleton_struct {X Y} fg :=
    ⟨fun s₁ s₂ ↦ by
      rcases s₁ with ⟨⟨m1a, m1b⟩, e₁, m₁, ⟨hb₁, heb₁⟩, ⟨ha₁, hma₁⟩, fac₁⟩
      rcases s₂ with ⟨⟨m2a, m2b⟩, e₂, m₂, ⟨hb₂, heb₂⟩, ⟨ha₂, hma₂⟩, fac₂⟩
      dsimp at hb₁ heb₁ ha₁ hma₁ hb₂ heb₂ ha₂ hma₂
      cases ha₁; cases ha₂; cases hb₁; cases hb₂
      have hf₁ : e₁.1 ≫ m₁.1 = fg.1 := congrArg (fun k : X ⟶ Y ↦ k.1) fac₁
      have hf₂ : e₂.1 ≫ m₂.1 = fg.1 := congrArg (fun k : X ⟶ Y ↦ k.1) fac₂
      have hg₁ : e₁.2 ≫ m₁.2 = fg.2 := congrArg (fun k : X ⟶ Y ↦ k.2) fac₁
      have hg₂ : e₂.2 ≫ m₂.2 = fg.2 := congrArg (fun k : X ⟶ Y ↦ k.2) fac₂
      rw [hma₁, eqToHom_refl, Category.comp_id] at hf₁
      rw [hma₂, eqToHom_refl, Category.comp_id] at hf₂
      rw [heb₁, eqToHom_refl, Category.id_comp] at hg₁
      rw [heb₂, eqToHom_refl, Category.id_comp] at hg₂
      refine (StrictFactorizationStruct.ext_iff _ _).mpr ⟨rfl, ?_, ?_⟩
      · ext
        · dsimp; rw [Category.comp_id, hf₁, hf₂]
        · dsimp; rw [Category.comp_id, heb₁, heb₂]
      · ext
        · dsimp; rw [Category.id_comp, hma₁, hma₂]
        · dsimp; rw [Category.id_comp, hg₂, hg₁]⟩

/-- Non-degenerate witness: on `(Fin 2) × (Fin 2)`, `(prodRightId, prodLeftId)` is a strict
factorization system in which neither class contains all morphisms nor consists solely of
identities. -/
theorem exists_nontrivial_isStrictFactorization :
    ∃ (C : Type) (_ : SmallCategory C) (_ : Nontrivial C) (E M : MorphismProperty C),
      IsStrictFactorization E M ∧ E ≠ ⊤ ∧ M ≠ ⊤ := by
  refine ⟨Fin 2 × Fin 2, inferInstance, inferInstance,
    prodRightId (Fin 2) (Fin 2), prodLeftId (Fin 2) (Fin 2), inferInstance, ?_, ?_⟩
  · intro htop
    let f : ((0 : Fin 2), (0 : Fin 2)) ⟶ ((0 : Fin 2), (1 : Fin 2)) :=
      (𝟙 (0 : Fin 2), homOfLE (by decide : (0 : Fin 2) ≤ 1))
    have hf : prodRightId (Fin 2) (Fin 2) f := by rw [htop]; trivial
    rcases hf with ⟨h01, _⟩
    exact Fin.zero_ne_one h01
  · intro htop
    let f : ((0 : Fin 2), (0 : Fin 2)) ⟶ ((1 : Fin 2), (0 : Fin 2)) :=
      (homOfLE (by decide : (0 : Fin 2) ≤ 1), 𝟙 (0 : Fin 2))
    have hf : prodLeftId (Fin 2) (Fin 2) f := by rw [htop]; trivial
    rcases hf with ⟨h01, _⟩
    exact Fin.zero_ne_one h01

/-- Orthogonal factorization systems do not imply strict factorization systems: on `Type 0`,
`(isomorphisms (Type 0), ⊤)` is an orthogonal factorization system that is not a strict
factorization system (witnessed by `Equiv.swap false true` on `Bool`). -/
theorem exists_orthogonal_not_strict :
    IsOrthogonalFactorization (isomorphisms (Type 0)) (⊤ : MorphismProperty (Type 0)) ∧
      ¬ IsStrictFactorization (isomorphisms (Type 0)) (⊤ : MorphismProperty (Type 0)) := by
  refine ⟨inferInstance, fun hS ↦ ?_⟩
  let swapHom : (Bool : Type 0) ⟶ (Bool : Type 0) := ↾(Equiv.swap false true)
  have hiso : isomorphisms (Type 0) swapHom := by
    change IsIso swapHom
    exact ⟨⟨swapHom, by ext b; cases b <;> rfl, by ext b; cases b <;> rfl⟩⟩
  rcases @IsStrictFactorization.eq_eqToHom_of_mem_both (Type 0) _ _ _ hS Bool Bool swapHom
      hiso trivial with ⟨_, hswap⟩
  have hft : swapHom false = false := by
    rw [hswap]
    rfl
  cases hft

end ProductAndSeparation

end CategoryTheory.MorphismProperty
