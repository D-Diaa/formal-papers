module

public import PaperLib.Logic.Propositional.BasicLogic.NominalSet
public import Mathlib.CategoryTheory.Iso

/-!
# Nominal PROPs and Their Category

This module formalizes nominal PROPs: strict symmetric monoidal categories whose objects are
finite sets of atoms `Finset A`, whose tensor product is disjoint union `X₁ ∪ X₂` with unit `∅`,
and whose morphisms carry canonical renamings along finite bijections `X ≃ Y`.

## Main definitions

* `CategoryTheory.NPropObj.castMor`, `CategoryTheory.NPropObj.finsetDisjointUnionEquiv`:
  arity-set transport and disjoint-union bijection combinators on `Finset A`.
* `CategoryTheory.NPropObj`: a nominal PROP over an atom type `A` with decidable equality, in
  morphism universe `v` with diagrammatic composition `comp : Hom X Y → Hom Y Z → Hom X Z`,
  partially defined disjoint-union tensor `tensor`, and bijection renamings `rename`.
* `CategoryTheory.NPropObj.delta`, `CategoryTheory.NPropObj.permEquiv`,
  `CategoryTheory.NPropObj.permRen`, `CategoryTheory.NPropObj.permRenInv`,
  `CategoryTheory.NPropObj.permAct`: singleton atom renamings and conjugation action of the
  finitary permutation group `Equiv.Perm.finitary A` on morphisms.
* `CategoryTheory.NPropObj.ArrowCarrier` and `CategoryTheory.NPropObj.supp_arrowCarrier`:
  the bundled arrow nominal set of a nominal PROP, whose least finite support over an infinite
  atom type `A` equals `x.dom ∪ x.cod`.
* `CategoryTheory.NPropHom` and `CategoryTheory.NPropObj.instCategory`: structure-preserving
  morphisms of nominal PROPs and their category structure.
* `CategoryTheory.NPropObj.bijNProp`: the concrete nominal PROP of finite bijections `X ≃ Y`,
  witnessing non-vacuity and non-degeneracy.
-/

universe u v

namespace CategoryTheory

open PaperLib
open scoped PaperLib.Nominal

public section

/-! ### Finset transport and disjoint-union bijection helpers -/

/-- Transport a morphism of a nominal PROP along equalities of domain and codomain atom sets. -/
@[expose]
def NPropObj.castMor {A : Type u} {Hom : Finset A → Finset A → Type v}
    {X X' Y Y' : Finset A} (hX : X = X') (hY : Y = Y') (f : Hom X Y) : Hom X' Y' :=
  hX ▸ hY ▸ f

/-- Definitional unfolding of `NPropObj.castMor`. -/
theorem NPropObj.castMor_def {A : Type u} {Hom : Finset A → Finset A → Type v}
    {X X' Y Y' : Finset A} (hX : X = X') (hY : Y = Y') (f : Hom X Y) :
    NPropObj.castMor hX hY f = (hX ▸ hY ▸ f) :=
  rfl

/-- Transport along reflexive domain and codomain equalities is the identity. -/
@[simp]
theorem NPropObj.castMor_rfl {A : Type u} {Hom : Finset A → Finset A → Type v}
    {X Y : Finset A} (f : Hom X Y) :
    NPropObj.castMor (Hom := Hom) rfl rfl f = f :=
  rfl

/-- Nested transports along `Finset A` equalities compose transitively. -/
@[simp]
theorem NPropObj.castMor_castMor {A : Type u} {Hom : Finset A → Finset A → Type v}
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Finset A}
    (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃) (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (f : Hom X₁ Y₁) :
    NPropObj.castMor hX₂ hY₂ (NPropObj.castMor hX₁ hY₁ f) =
      NPropObj.castMor (hX₁.trans hX₂) (hY₁.trans hY₂) f := by
  subst hX₁; subst hX₂; subst hY₁; subst hY₂; rfl

/-- Equivalence relating `castMor hX hY f = g` to the inverse transport
`f = castMor hX.symm hY.symm g`. -/
theorem NPropObj.castMor_eq_iff {A : Type u} {Hom : Finset A → Finset A → Type v}
    {X X' Y Y' : Finset A} (hX : X = X') (hY : Y = Y') (f : Hom X Y) (g : Hom X' Y') :
    NPropObj.castMor hX hY f = g ↔ f = NPropObj.castMor hX.symm hY.symm g := by
  subst hX; subst hY; rfl

/-- Combine bijections `e₁ : X₁ ≃ Y₁` and `e₂ : X₂ ≃ Y₂` on disjoint finite atom sets into a
bijection `↥(X₁ ∪ X₂) ≃ ↥(Y₁ ∪ Y₂)`. -/
@[expose]
def NPropObj.finsetDisjointUnionEquiv {A : Type u} [DecidableEq A]
    {X₁ Y₁ X₂ Y₂ : Finset A} (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (e₁ : ↥X₁ ≃ ↥Y₁) (e₂ : ↥X₂ ≃ ↥Y₂) : ↥(X₁ ∪ X₂) ≃ ↥(Y₁ ∪ Y₂) where
  toFun x :=
    if hx : x.1 ∈ X₁ then
      ⟨(e₁ ⟨x.1, hx⟩).1, Finset.mem_union_left Y₂ (e₁ ⟨x.1, hx⟩).2⟩
    else
      let hx₂ : x.1 ∈ X₂ := (Finset.mem_union.mp x.2).resolve_left hx
      ⟨(e₂ ⟨x.1, hx₂⟩).1, Finset.mem_union_right Y₁ (e₂ ⟨x.1, hx₂⟩).2⟩
  invFun y :=
    if hy : y.1 ∈ Y₁ then
      ⟨(e₁.symm ⟨y.1, hy⟩).1, Finset.mem_union_left X₂ (e₁.symm ⟨y.1, hy⟩).2⟩
    else
      let hy₂ : y.1 ∈ Y₂ := (Finset.mem_union.mp y.2).resolve_left hy
      ⟨(e₂.symm ⟨y.1, hy₂⟩).1, Finset.mem_union_right X₁ (e₂.symm ⟨y.1, hy₂⟩).2⟩
  left_inv x := by
    ext
    dsimp only
    split_ifs with hx h₁ h₂
    · simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
    · exact absurd (e₁ ⟨x.1, hx⟩).2 h₁
    · exact absurd h₂ (Finset.disjoint_right.mp hY (e₂ _).2)
    · simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv y := by
    ext
    dsimp only
    split_ifs with hy h₁ h₂
    · simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
    · exact absurd (e₁.symm ⟨y.1, hy⟩).2 h₁
    · exact absurd h₂ (Finset.disjoint_right.mp hX (e₂.symm _).2)
    · simp only [Subtype.coe_eta, Equiv.apply_symm_apply]

/-- Action of `finsetDisjointUnionEquiv` on elements lying in the left summand `X₁`. -/
@[simp]
theorem NPropObj.finsetDisjointUnionEquiv_apply_left {A : Type u} [DecidableEq A]
    {X₁ Y₁ X₂ Y₂ : Finset A} (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (e₁ : ↥X₁ ≃ ↥Y₁) (e₂ : ↥X₂ ≃ ↥Y₂) {x : ↥(X₁ ∪ X₂)} (hx : x.1 ∈ X₁) :
    NPropObj.finsetDisjointUnionEquiv hX hY e₁ e₂ x =
      ⟨(e₁ ⟨x.1, hx⟩).1, Finset.mem_union_left Y₂ (e₁ ⟨x.1, hx⟩).2⟩ := by
  ext
  simp [finsetDisjointUnionEquiv, hx]

/-- Action of `finsetDisjointUnionEquiv` on elements lying in the right summand `X₂`. -/
@[simp]
theorem NPropObj.finsetDisjointUnionEquiv_apply_right {A : Type u} [DecidableEq A]
    {X₁ Y₁ X₂ Y₂ : Finset A} (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (e₁ : ↥X₁ ≃ ↥Y₁) (e₂ : ↥X₂ ≃ ↥Y₂) {x : ↥(X₁ ∪ X₂)} (hx : x.1 ∈ X₂) :
    NPropObj.finsetDisjointUnionEquiv hX hY e₁ e₂ x =
      ⟨(e₂ ⟨x.1, hx⟩).1, Finset.mem_union_right Y₁ (e₂ ⟨x.1, hx⟩).2⟩ := by
  ext
  have hnot : x.1 ∉ X₁ := Finset.disjoint_right.mp hX hx
  simp [finsetDisjointUnionEquiv, hnot]

/-- The inverse of `finsetDisjointUnionEquiv` is the disjoint-union equivalence of the inverses. -/
@[simp]
theorem NPropObj.finsetDisjointUnionEquiv_symm {A : Type u} [DecidableEq A]
    {X₁ Y₁ X₂ Y₂ : Finset A} (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (e₁ : ↥X₁ ≃ ↥Y₁) (e₂ : ↥X₂ ≃ ↥Y₂) :
    (NPropObj.finsetDisjointUnionEquiv hX hY e₁ e₂).symm =
      NPropObj.finsetDisjointUnionEquiv hY hX e₁.symm e₂.symm :=
  rfl

/-- Disjoint union of identity bijections is the identity bijection on the union. -/
@[simp]
theorem NPropObj.finsetDisjointUnionEquiv_refl {A : Type u} [DecidableEq A]
    {X₁ X₂ : Finset A} (hX : Disjoint X₁ X₂) :
    NPropObj.finsetDisjointUnionEquiv hX hX (Equiv.refl ↥X₁) (Equiv.refl ↥X₂) =
      Equiv.refl ↥(X₁ ∪ X₂) := by
  ext x
  by_cases hx : x.1 ∈ X₁
  · simp [hx]
  · have hx₂ : x.1 ∈ X₂ := (Finset.mem_union.mp x.2).resolve_left hx
    simp [hx₂]

/-- Composition distributes over `finsetDisjointUnionEquiv`. -/
theorem NPropObj.finsetDisjointUnionEquiv_trans {A : Type u} [DecidableEq A]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Finset A} (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (hZ : Disjoint Z₁ Z₂) (f₁ : ↥X₁ ≃ ↥Y₁) (g₁ : ↥Y₁ ≃ ↥Z₁)
    (f₂ : ↥X₂ ≃ ↥Y₂) (g₂ : ↥Y₂ ≃ ↥Z₂) :
    (NPropObj.finsetDisjointUnionEquiv hX hY f₁ f₂).trans
        (NPropObj.finsetDisjointUnionEquiv hY hZ g₁ g₂) =
      NPropObj.finsetDisjointUnionEquiv hX hZ (f₁.trans g₁) (f₂.trans g₂) := by
  ext x
  by_cases hx : x.1 ∈ X₁
  · simp [hx, (f₁ ⟨x.1, hx⟩).2]
  · have hx₂ : x.1 ∈ X₂ := (Finset.mem_union.mp x.2).resolve_left hx
    simp [hx₂, (f₂ ⟨x.1, hx₂⟩).2]

/-! ### Nominal PROPs -/

/-- A nominal PROP over an atom type `A`: a symmetric monoidal category whose objects are finite
atom sets `Finset A`, with disjoint union `X₁ ∪ X₂` as tensor product, `∅` as unit, diagrammatic
composition `comp`, and canonical renamings along finite bijections `X ≃ Y`. -/
structure NPropObj (A : Type u) [DecidableEq A] : Type (max u (v + 1)) where
  /-- Morphisms from finite atom set `X` to finite atom set `Y`. -/
  Hom : Finset A → Finset A → Type v
  /-- Identity morphism on a finite atom set `X`. -/
  id (X : Finset A) : Hom X X
  /-- Diagrammatic (left-to-right) composition of morphisms. -/
  comp {X Y Z : Finset A} : Hom X Y → Hom Y Z → Hom X Z
  /-- Left identity law for composition. -/
  id_comp {X Y : Finset A} (f : Hom X Y) : comp (id X) f = f
  /-- Right identity law for composition. -/
  comp_id {X Y : Finset A} (f : Hom X Y) : comp f (id Y) = f
  /-- Associativity of composition. -/
  comp_assoc {X Y Z W : Finset A} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W) :
    comp (comp f g) h = comp f (comp g h)
  /-- Disjoint parallel (monoidal) product of morphisms. -/
  tensor {X₁ Y₁ X₂ Y₂ : Finset A} (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) :
    Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (X₁ ∪ X₂) (Y₁ ∪ Y₂)
  /-- Disjoint parallel product of identities is the identity on the union. -/
  tensor_id {X₁ X₂ : Finset A} (hX : Disjoint X₁ X₂) :
    tensor hX hX (id X₁) (id X₂) = id (X₁ ∪ X₂)
  /-- Bifunctoriality (interchange law) of `tensor` and `comp`. -/
  interchange {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (hZ : Disjoint Z₁ Z₂)
    (f₁ : Hom X₁ Y₁) (g₁ : Hom Y₁ Z₁) (f₂ : Hom X₂ Y₂) (g₂ : Hom Y₂ Z₂) :
    tensor hX hZ (comp f₁ g₁) (comp f₂ g₂) = comp (tensor hX hY f₁ f₂) (tensor hY hZ g₁ g₂)
  /-- Strict left unit law for `tensor` with `id ∅`. -/
  tensor_empty_left {X Y : Finset A} (f : Hom X Y) :
    NPropObj.castMor (Finset.empty_union X) (Finset.empty_union Y)
      (tensor (Finset.disjoint_empty_left X) (Finset.disjoint_empty_left Y) (id ∅) f) = f
  /-- Symmetry (commutativity) law for `tensor`. -/
  tensor_comm {X₁ Y₁ X₂ Y₂ : Finset A} (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) :
    NPropObj.castMor (Finset.union_comm X₁ X₂) (Finset.union_comm Y₁ Y₂) (tensor hX hY f g) =
      tensor hX.symm hY.symm g f
  /-- Strict associativity law for `tensor`. -/
  tensor_assoc {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Finset A}
    (hX₁₂ : Disjoint X₁ X₂) (hX₁₂_₃ : Disjoint (X₁ ∪ X₂) X₃)
    (hX₂₃ : Disjoint X₂ X₃) (hX₁_₂₃ : Disjoint X₁ (X₂ ∪ X₃))
    (hY₁₂ : Disjoint Y₁ Y₂) (hY₁₂_₃ : Disjoint (Y₁ ∪ Y₂) Y₃)
    (hY₂₃ : Disjoint Y₂ Y₃) (hY₁_₂₃ : Disjoint Y₁ (Y₂ ∪ Y₃))
    (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) (h : Hom X₃ Y₃) :
    NPropObj.castMor (Finset.union_assoc X₁ X₂ X₃) (Finset.union_assoc Y₁ Y₂ Y₃)
      (tensor hX₁₂_₃ hY₁₂_₃ (tensor hX₁₂ hY₁₂ f g) h) =
    tensor hX₁_₂₃ hY₁_₂₃ f (tensor hX₂₃ hY₂₃ g h)
  /-- Canonical renaming morphism induced by a bijection `X ≃ Y`. -/
  rename {X Y : Finset A} (e : ↥X ≃ ↥Y) : Hom X Y
  /-- The identity bijection induces the identity morphism. -/
  rename_refl (X : Finset A) : rename (Equiv.refl ↥X) = id X
  /-- Composition of renamings matches composition of bijections. -/
  rename_trans {X Y Z : Finset A} (e₁ : ↥X ≃ ↥Y) (e₂ : ↥Y ≃ ↥Z) :
    comp (rename e₁) (rename e₂) = rename (e₁.trans e₂)
  /-- Parallel product of renamings matches the disjoint union of bijections. -/
  rename_tensor {X₁ Y₁ X₂ Y₂ : Finset A} (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (e₁ : ↥X₁ ≃ ↥Y₁) (e₂ : ↥X₂ ≃ ↥Y₂) :
    tensor hX hY (rename e₁) (rename e₂) =
      rename (NPropObj.finsetDisjointUnionEquiv hX hY e₁ e₂)

attribute [simp] NPropObj.id_comp NPropObj.comp_id NPropObj.tensor_id
  NPropObj.tensor_empty_left NPropObj.rename_refl

namespace NPropObj

section DerivedAPI

variable {A : Type u} [DecidableEq A] (C : NPropObj.{u, v} A)

/-- Transport a morphism of a nominal PROP `C` along source and target atom-set equalities. -/
@[expose]
def castHom {X X' Y Y' : Finset A} (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) :
    C.Hom X' Y' :=
  castMor hX hY f

/-- Definitional unfolding of `NPropObj.castHom`. -/
theorem castHom_def {X X' Y Y' : Finset A} (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) :
    C.castHom hX hY f = castMor hX hY f :=
  rfl

/-- Reflexive `castHom` is the identity. -/
@[simp]
theorem castHom_rfl {X Y : Finset A} (f : C.Hom X Y) : C.castHom rfl rfl f = f :=
  rfl

/-- Nested `castHom` applications compose transitively. -/
@[simp]
theorem castHom_castHom {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Finset A}
    (hX₁ : X₁ = X₂) (hX₂ : X₂ = X₃) (hY₁ : Y₁ = Y₂) (hY₂ : Y₂ = Y₃) (f : C.Hom X₁ Y₁) :
    C.castHom hX₂ hY₂ (C.castHom hX₁ hY₁ f) =
      C.castHom (hX₁.trans hX₂) (hY₁.trans hY₂) f :=
  castMor_castMor hX₁ hX₂ hY₁ hY₂ f

/-- Transporting an identity morphism along equal domain and codomain equalities yields an
identity morphism. -/
@[simp]
theorem castMor_id {X X' : Finset A} (hX : X = X') :
    castMor (Hom := C.Hom) hX hX (C.id X) = C.id X' := by
  subst hX; rfl

/-- Left domain transport commutes out of composition. -/
@[simp]
theorem comp_castMor_left {X X' Y Z : Finset A} (hX : X = X')
    (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp (castMor hX rfl f) g = castMor hX rfl (C.comp f g) := by
  subst hX; rfl

/-- Right codomain transport commutes out of composition. -/
@[simp]
theorem comp_castMor_right {X Y Z Z' : Finset A} (hZ : Z = Z')
    (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp f (castMor rfl hZ g) = castMor rfl hZ (C.comp f g) := by
  subst hZ; rfl

/-- Middle transport shifts across composition. -/
theorem comp_castMor_mid {X Y Y' Z : Finset A} (hY : Y = Y')
    (f : C.Hom X Y) (g : C.Hom Y' Z) :
    C.comp (castMor rfl hY f) g = C.comp f (castMor hY.symm rfl g) := by
  subst hY; rfl

/-- Composition respects simultaneous transport of endpoints. -/
@[simp]
theorem castMor_comp {X X' Y Y' Z Z' : Finset A}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.comp (castMor hX hY f) (castMor hY hZ g) = castMor hX hZ (C.comp f g) := by
  subst hX; subst hY; subst hZ; rfl

/-- Tensor product respects transport of domain and codomain atom sets. -/
theorem castMor_tensor {X₁ X₁' Y₁ Y₁' X₂ X₂' Y₂ Y₂' : Finset A}
    (hX₁ : X₁ = X₁') (hY₁ : Y₁ = Y₁') (hX₂ : X₂ = X₂') (hY₂ : Y₂ = Y₂')
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (hX' : Disjoint X₁' X₂') (hY' : Disjoint Y₁' Y₂')
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    C.tensor hX' hY' (castMor hX₁ hY₁ f) (castMor hX₂ hY₂ g) =
      castMor (congrArg₂ (· ∪ ·) hX₁ hX₂) (congrArg₂ (· ∪ ·) hY₁ hY₂)
        (C.tensor hX hY f g) := by
  subst hX₁; subst hY₁; subst hX₂; subst hY₂; rfl

/-- Strict right unit law for `tensor` with `id ∅`, derived from `tensor_comm` and
`tensor_empty_left`. -/
@[simp]
theorem tensor_empty_right {X Y : Finset A} (f : C.Hom X Y) :
    castMor (Finset.union_empty X) (Finset.union_empty Y)
      (C.tensor (Finset.disjoint_empty_right X) (Finset.disjoint_empty_right Y) f (C.id ∅)) =
    f := by
  have hcomm := C.tensor_comm (Finset.disjoint_empty_left X) (Finset.disjoint_empty_left Y)
    (C.id ∅) f
  have hcast := congrArg (castMor (Finset.union_empty X) (Finset.union_empty Y)) hcomm
  rw [castMor_castMor] at hcast
  simpa [C.tensor_empty_left f] using hcast.symm

/-- Composing the inverse renaming followed by a renaming yields the identity. -/
@[simp]
theorem rename_symm_comp {X Y : Finset A} (e : ↥X ≃ ↥Y) :
    C.comp (C.rename e.symm) (C.rename e) = C.id Y := by
  rw [C.rename_trans, Equiv.symm_trans_self, C.rename_refl]

/-- Composing a renaming followed by its inverse yields the identity. -/
@[simp]
theorem comp_rename_symm {X Y : Finset A} (e : ↥X ≃ ↥Y) :
    C.comp (C.rename e) (C.rename e.symm) = C.id X := by
  rw [C.rename_trans, Equiv.self_trans_symm, C.rename_refl]

/-- Renaming morphisms coincide when their underlying bijections agree on element values under
domain and codomain set equalities. -/
theorem rename_castMor {X X' Y Y' : Finset A} (hX : X = X') (hY : Y = Y')
    (e : ↥X ≃ ↥Y) (e' : ↥X' ≃ ↥Y')
    (he : ∀ (a : A) (ha : a ∈ X) (ha' : a ∈ X'), (e ⟨a, ha⟩).1 = (e' ⟨a, ha'⟩).1) :
    castMor hX hY (C.rename e) = C.rename e' := by
  subst hX; subst hY
  rw [castMor_rfl]
  congr 1
  ext ⟨a, ha⟩
  exact he a ha ha

/-- Canonical bijection between singleton atom sets `{a} ≃ {b}`. -/
@[expose]
def singletonEquiv {A : Type u} (a b : A) :
    ↥({a} : Finset A) ≃ ↥({b} : Finset A) where
  toFun _ := ⟨b, Finset.mem_singleton_self b⟩
  invFun _ := ⟨a, Finset.mem_singleton_self a⟩
  left_inv x := Subtype.ext (Finset.mem_singleton.mp x.2).symm
  right_inv y := Subtype.ext (Finset.mem_singleton.mp y.2).symm

/-- The canonical singleton renaming morphism `{a} → {b}` in `C`. -/
@[expose]
def delta (a b : A) : C.Hom {a} {b} :=
  C.rename (singletonEquiv a b)

/-- Definitional unfolding of `NPropObj.delta`. -/
theorem delta_def (a b : A) : C.delta a b = C.rename (singletonEquiv a b) :=
  rfl

/-- Singleton renaming from an atom to itself is the identity morphism on `{a}`. -/
@[simp]
theorem delta_self (a : A) : C.delta a a = C.id {a} := by
  rw [delta_def, ← C.rename_refl {a}]
  congr 1
  ext ⟨x, hx⟩
  exact (Finset.mem_singleton.mp hx).symm

/-- Sequential composition of singleton renamings `{a} → {b}` and `{b} → {c}` equals `{a} → {c}`. -/
@[simp]
theorem delta_comp_delta (a b c : A) :
    C.comp (C.delta a b) (C.delta b c) = C.delta a c := by
  rw [delta_def, delta_def, delta_def, C.rename_trans]
  congr 1

/-! ### Finitary permutation action on nominal PROP morphisms -/

omit [DecidableEq A] in
/-- Canonical bijection `X ≃ π • X` induced by a finitary permutation `π`. -/
@[expose]
def permEquiv (π : ↥(Equiv.Perm.finitary A)) (X : Finset A) : ↥X ≃ ↥(π • X) where
  toFun x := ⟨(π : Equiv.Perm A) x.1, (Nominal.mem_smul_finset_iff π X x.1).mpr x.2⟩
  invFun y := ⟨(π : Equiv.Perm A).symm y.1, by
    rw [← Nominal.mem_smul_finset_iff π X]
    simp⟩
  left_inv x := Subtype.ext ((π : Equiv.Perm A).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((π : Equiv.Perm A).apply_symm_apply y.1)

omit [DecidableEq A] in
/-- Forward action of `permEquiv` on atom values. -/
@[simp]
theorem permEquiv_apply (π : ↥(Equiv.Perm.finitary A)) (X : Finset A) (x : ↥X) :
    (permEquiv π X x).1 = (π : Equiv.Perm A) x.1 :=
  rfl

omit [DecidableEq A] in
/-- Inverse action of `permEquiv` on atom values. -/
@[simp]
theorem permEquiv_symm_apply (π : ↥(Equiv.Perm.finitary A)) (X : Finset A) (y : ↥(π • X)) :
    ((permEquiv π X).symm y).1 = (π : Equiv.Perm A).symm y.1 :=
  rfl

/-- Forward renaming morphism `X → π • X` induced by a finitary permutation `π`. -/
@[expose]
def permRen (π : ↥(Equiv.Perm.finitary A)) (X : Finset A) : C.Hom X (π • X) :=
  C.rename (permEquiv π X)

/-- Definitional unfolding of `NPropObj.permRen`. -/
theorem permRen_def (π : ↥(Equiv.Perm.finitary A)) (X : Finset A) :
    C.permRen π X = C.rename (permEquiv π X) :=
  rfl

/-- Backward renaming morphism `π • X → X` induced by the inverse of `π`. -/
@[expose]
def permRenInv (π : ↥(Equiv.Perm.finitary A)) (X : Finset A) : C.Hom (π • X) X :=
  C.rename (permEquiv π X).symm

/-- Definitional unfolding of `NPropObj.permRenInv`. -/
theorem permRenInv_def (π : ↥(Equiv.Perm.finitary A)) (X : Finset A) :
    C.permRenInv π X = C.rename (permEquiv π X).symm :=
  rfl

/-- Composing `permRen` with `permRenInv` gives the identity on `X`. -/
@[simp]
theorem permRen_comp_permRenInv (π : ↥(Equiv.Perm.finitary A)) (X : Finset A) :
    C.comp (C.permRen π X) (C.permRenInv π X) = C.id X :=
  C.comp_rename_symm (permEquiv π X)

/-- Composing `permRenInv` with `permRen` gives the identity on `π • X`. -/
@[simp]
theorem permRenInv_comp_permRen (π : ↥(Equiv.Perm.finitary A)) (X : Finset A) :
    C.comp (C.permRenInv π X) (C.permRen π X) = C.id (π • X) :=
  C.rename_symm_comp (permEquiv π X)

/-- Conjugation action of a finitary permutation `π` on a morphism `f : C.Hom X Y`, producing a
morphism `C.Hom (π • X) (π • Y)`. -/
@[expose]
def permAct (π : ↥(Equiv.Perm.finitary A)) {X Y : Finset A} (f : C.Hom X Y) :
    C.Hom (π • X) (π • Y) :=
  C.comp (C.permRenInv π X) (C.comp f (C.permRen π Y))

/-- Definitional unfolding of `NPropObj.permAct`. -/
theorem permAct_def (π : ↥(Equiv.Perm.finitary A)) {X Y : Finset A} (f : C.Hom X Y) :
    C.permAct π f = C.comp (C.permRenInv π X) (C.comp f (C.permRen π Y)) :=
  rfl

/-- Finitary permutation action distributes over finite unions of atom sets. -/
theorem smul_union (π : ↥(Equiv.Perm.finitary A)) (X₁ X₂ : Finset A) :
    π • (X₁ ∪ X₂) = (π • X₁) ∪ (π • X₂) := by
  ext a
  have ha : (π : Equiv.Perm A) ((π : Equiv.Perm A).symm a) = a :=
    (π : Equiv.Perm A).apply_symm_apply a
  conv_lhs => rw [← ha]
  conv_rhs => rw [Finset.mem_union, ← ha]
  simp only [Nominal.mem_smul_finset_iff, Finset.mem_union]

omit [DecidableEq A] in
/-- Finitary permutation action preserves disjointness of finite atom sets. -/
theorem disjoint_smul (π : ↥(Equiv.Perm.finitary A)) {X₁ X₂ : Finset A}
    (h : Disjoint X₁ X₂) : Disjoint (π • X₁) (π • X₂) := by
  rw [Finset.disjoint_left] at h ⊢
  intro a ha₁ ha₂
  have ha : (π : Equiv.Perm A) ((π : Equiv.Perm A).symm a) = a :=
    (π : Equiv.Perm A).apply_symm_apply a
  rw [← ha, Nominal.mem_smul_finset_iff] at ha₁ ha₂
  exact h ha₁ ha₂

omit [DecidableEq A] in
/-- Finitary permutation action on a singleton atom set moves its unique element. -/
theorem smul_singleton (π : ↥(Equiv.Perm.finitary A)) (a : A) :
    π • ({a} : Finset A) = {(π : Equiv.Perm A) a} := by
  ext b
  have hb : (π : Equiv.Perm A) ((π : Equiv.Perm A).symm b) = b :=
    (π : Equiv.Perm A).apply_symm_apply b
  conv_lhs => rw [← hb]
  rw [Nominal.mem_smul_finset_iff, Finset.mem_singleton, Finset.mem_singleton]
  constructor
  · intro h; rw [← h, hb]
  · intro h; rw [h]; exact (π : Equiv.Perm A).symm_apply_apply a

omit [DecidableEq A] in
/-- A finitary permutation fixing every atom in `X` stabilizes `X`. -/
theorem smul_eq_self_of_fixes {π : ↥(Equiv.Perm.finitary A)} {X : Finset A}
    (hfix : ∀ a ∈ X, (π : Equiv.Perm A) a = a) : π • X = X := by
  ext a
  change a ∈ X.map (π : Equiv.Perm A).toEmbedding ↔ a ∈ X
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, fun ha ↦ ⟨a, ha, hfix a ha⟩⟩
  rintro ⟨b, hb, rfl⟩
  rwa [hfix b hb]

private theorem permRen_one (X : Finset A) :
    castMor rfl (one_smul ↥(Equiv.Perm.finitary A) X) (C.permRen 1 X) = C.id X := by
  rw [permRen_def, ← C.rename_refl X]
  exact C.rename_castMor rfl (one_smul _ X) _ _ fun _ _ _ ↦ rfl

private theorem permRenInv_one (X : Finset A) :
    castMor (one_smul ↥(Equiv.Perm.finitary A) X) rfl (C.permRenInv 1 X) = C.id X := by
  rw [permRenInv_def, ← C.rename_refl X]
  exact C.rename_castMor (one_smul _ X) rfl _ _ fun _ _ _ ↦ rfl

private theorem permRen_mul (π σ : ↥(Equiv.Perm.finitary A)) (X : Finset A) :
    castMor rfl (mul_smul π σ X) (C.permRen (π * σ) X) =
      C.comp (C.permRen σ X) (C.permRen π (σ • X)) := by
  rw [permRen_def, permRen_def, permRen_def, C.rename_trans]
  exact C.rename_castMor rfl (mul_smul π σ X) _ _ fun _ _ _ ↦ rfl

private theorem permRenInv_mul (π σ : ↥(Equiv.Perm.finitary A)) (X : Finset A) :
    castMor (mul_smul π σ X) rfl (C.permRenInv (π * σ) X) =
      C.comp (C.permRenInv π (σ • X)) (C.permRenInv σ X) := by
  rw [permRenInv_def, permRenInv_def, permRenInv_def, C.rename_trans]
  exact C.rename_castMor (mul_smul π σ X) rfl _ _ fun a _ _ ↦ by
    simp [Subgroup.coe_mul, Equiv.Perm.mul_def]

/-- The identity permutation acts trivially on morphisms (modulo `1 • X = X`). -/
theorem permAct_one {X Y : Finset A} (f : C.Hom X Y) :
    castMor (one_smul ↥(Equiv.Perm.finitary A) X) (one_smul ↥(Equiv.Perm.finitary A) Y)
      (C.permAct 1 f) = f := by
  rw [permAct_def, ← C.castMor_comp (one_smul _ X) rfl (one_smul _ Y),
    ← C.comp_castMor_right (one_smul _ Y), permRenInv_one, permRen_one, C.comp_id, C.id_comp]

/-- Action of a product of finitary permutations equals iterated action. -/
theorem permAct_mul (π σ : ↥(Equiv.Perm.finitary A)) {X Y : Finset A} (f : C.Hom X Y) :
    castMor (mul_smul π σ X) (mul_smul π σ Y) (C.permAct (π * σ) f) =
      C.permAct π (C.permAct σ f) := by
  rw [permAct_def, ← C.castMor_comp (mul_smul π σ X) rfl (mul_smul π σ Y),
    ← C.comp_castMor_right (mul_smul π σ Y), permRenInv_mul, permRen_mul,
    permAct_def, permAct_def]
  simp only [C.comp_assoc]

/-- Any finitary permutation maps `id X` to `id (π • X)`. -/
@[simp]
theorem permAct_id (π : ↥(Equiv.Perm.finitary A)) (X : Finset A) :
    C.permAct π (C.id X) = C.id (π • X) := by
  rw [permAct_def, C.id_comp, permRenInv_comp_permRen]

/-- Permutation action distributes over diagrammatic composition. -/
@[simp]
theorem permAct_comp (π : ↥(Equiv.Perm.finitary A)) {X Y Z : Finset A}
    (f : C.Hom X Y) (g : C.Hom Y Z) :
    C.permAct π (C.comp f g) = C.comp (C.permAct π f) (C.permAct π g) := by
  rw [permAct_def, permAct_def, permAct_def]
  simp only [C.comp_assoc]
  congr 2
  rw [← C.comp_assoc (C.permRen π Y), permRen_comp_permRenInv, C.id_comp]

/-- Permutation action distributes over disjoint parallel product `tensor`. -/
theorem permAct_tensor (π : ↥(Equiv.Perm.finitary A)) {X₁ Y₁ X₂ Y₂ : Finset A}
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂) (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    castMor (smul_union π X₁ X₂) (smul_union π Y₁ Y₂)
      (C.permAct π (C.tensor hX hY f g)) =
    C.tensor (disjoint_smul π hX) (disjoint_smul π hY) (C.permAct π f) (C.permAct π g) := by
  have hX' := disjoint_smul π hX
  have hY' := disjoint_smul π hY
  have hRenInv : castMor (smul_union π X₁ X₂) rfl (C.permRenInv π (X₁ ∪ X₂)) =
      C.tensor hX' hX (C.permRenInv π X₁) (C.permRenInv π X₂) := by
    rw [permRenInv_def, permRenInv_def, permRenInv_def, C.rename_tensor]
    refine C.rename_castMor (smul_union π X₁ X₂) rfl _ _ fun a _ ha' ↦ ?_
    by_cases ha₁ : a ∈ π • X₁
    · simp [ha₁]
    · have ha₂ : a ∈ π • X₂ := (Finset.mem_union.mp ha').resolve_left ha₁
      simp [ha₂]
  have hRen : castMor rfl (smul_union π Y₁ Y₂) (C.permRen π (Y₁ ∪ Y₂)) =
      C.tensor hY hY' (C.permRen π Y₁) (C.permRen π Y₂) := by
    rw [permRen_def, permRen_def, permRen_def, C.rename_tensor]
    refine C.rename_castMor rfl (smul_union π Y₁ Y₂) _ _ fun a _ ha' ↦ ?_
    by_cases ha₁ : a ∈ Y₁
    · simp [ha₁]
    · have ha₂ : a ∈ Y₂ := (Finset.mem_union.mp ha').resolve_left ha₁
      simp [ha₂]
  rw [permAct_def, ← C.castMor_comp (smul_union π X₁ X₂) rfl (smul_union π Y₁ Y₂),
    ← C.comp_castMor_right (smul_union π Y₁ Y₂), hRenInv, hRen,
    ← C.interchange hX hY hY', ← C.interchange hX' hX hY']
  rfl

/-- Permutation action conjugates renaming morphisms along `permEquiv`. -/
theorem permAct_rename (π : ↥(Equiv.Perm.finitary A)) {X Y : Finset A} (e : ↥X ≃ ↥Y) :
    C.permAct π (C.rename e) =
      C.rename (((permEquiv π X).symm.trans e).trans (permEquiv π Y)) := by
  rw [permAct_def, permRenInv_def, permRen_def, C.rename_trans, C.rename_trans]
  rfl

/-- Permutation action moves singleton renamings equivariantly. -/
@[simp]
theorem permAct_delta (π : ↥(Equiv.Perm.finitary A)) (a b : A) :
    castMor (smul_singleton π a) (smul_singleton π b) (C.permAct π (C.delta a b)) =
      C.delta ((π : Equiv.Perm A) a) ((π : Equiv.Perm A) b) := by
  rw [delta_def, delta_def, permAct_rename]
  exact C.rename_castMor (smul_singleton π a) (smul_singleton π b) _ _ fun _ _ _ ↦ rfl

/-- Permutation action commutes with `castMor` transport. -/
@[simp]
theorem permAct_castMor (π : ↥(Equiv.Perm.finitary A)) {X X' Y Y' : Finset A}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) :
    C.permAct π (castMor hX hY f) =
      castMor (congrArg (π • ·) hX) (congrArg (π • ·) hY) (C.permAct π f) := by
  subst hX; subst hY; rfl

/-- Any finitary permutation fixing every atom in `X ∪ Y` leaves `f : C.Hom X Y` unchanged. -/
theorem permAct_eq_of_fixes {π : ↥(Equiv.Perm.finitary A)} {X Y : Finset A}
    (f : C.Hom X Y) (hfix : ∀ a ∈ X ∪ Y, (π : Equiv.Perm A) a = a) :
    castMor
      (smul_eq_self_of_fixes (fun a ha ↦ hfix a (Finset.mem_union_left Y ha)))
      (smul_eq_self_of_fixes (fun a ha ↦ hfix a (Finset.mem_union_right X ha)))
      (C.permAct π f) = f := by
  have hX : π • X = X := smul_eq_self_of_fixes fun a ha ↦ hfix a (Finset.mem_union_left Y ha)
  have hY : π • Y = Y := smul_eq_self_of_fixes fun a ha ↦ hfix a (Finset.mem_union_right X ha)
  have hInv : castMor hX rfl (C.permRenInv π X) = C.id X := by
    rw [permRenInv_def, ← C.rename_refl X]
    refine C.rename_castMor hX rfl _ _ fun a _ ha' ↦ ?_
    change (π : Equiv.Perm A).symm a = a
    exact ((π : Equiv.Perm A).symm_apply_eq).mpr (hfix a (Finset.mem_union_left Y ha')).symm
  have hFwd : castMor rfl hY (C.permRen π Y) = C.id Y := by
    rw [permRen_def, ← C.rename_refl Y]
    refine C.rename_castMor rfl hY _ _ fun a ha _ ↦ ?_
    exact hfix a (Finset.mem_union_right X ha)
  rw [permAct_def, ← C.castMor_comp hX rfl hY, ← C.comp_castMor_right hY, hInv, hFwd,
    C.comp_id, C.id_comp]

/-! ### Arrow nominal set and support theorem -/

/-- Bundled morphisms of a nominal PROP `C` as a single carrier type for the nominal action. -/
structure ArrowCarrier : Type (max u v) where
  /-- Domain atom set of the morphism. -/
  dom : Finset A
  /-- Codomain atom set of the morphism. -/
  cod : Finset A
  /-- Underlying morphism in `C.Hom dom cod`. -/
  hom : C.Hom dom cod

/-- Extensionality for `ArrowCarrier C` using `castMor` transport along domain and codomain
equalities. -/
@[ext (iff := false)]
theorem ArrowCarrier.ext {C : NPropObj.{u, v} A} {x y : ArrowCarrier C}
    (hdom : x.dom = y.dom) (hcod : x.cod = y.cod)
    (hhom : castMor hdom hcod x.hom = y.hom) : x = y := by
  rcases x with ⟨xd, xc, xh⟩
  rcases y with ⟨yd, yc, yh⟩
  dsimp at hdom hcod hhom
  subst hdom; subst hcod
  rw [castMor_rfl] at hhom
  subst hhom
  rfl

/-- Scalar action of `Equiv.Perm.finitary A` on `ArrowCarrier C`. -/
instance ArrowCarrier.instSMul {C : NPropObj.{u, v} A} :
    SMul ↥(Equiv.Perm.finitary A) (ArrowCarrier C) where
  smul π x := ⟨π • x.dom, π • x.cod, C.permAct π x.hom⟩

/-- Domain of a permuted arrow is the permuted domain. -/
@[simp]
theorem ArrowCarrier.smul_dom {C : NPropObj.{u, v} A}
    (π : ↥(Equiv.Perm.finitary A)) (x : ArrowCarrier C) :
    (π • x).dom = π • x.dom :=
  rfl

/-- Codomain of a permuted arrow is the permuted codomain. -/
@[simp]
theorem ArrowCarrier.smul_cod {C : NPropObj.{u, v} A}
    (π : ↥(Equiv.Perm.finitary A)) (x : ArrowCarrier C) :
    (π • x).cod = π • x.cod :=
  rfl

/-- Definitional characterization of the underlying morphism of `π • x`. -/
theorem ArrowCarrier.smul_hom {C : NPropObj.{u, v} A}
    (π : ↥(Equiv.Perm.finitary A)) (x : ArrowCarrier C) :
    (π • x).hom = C.permAct π x.hom :=
  rfl

/-- Group action of `Equiv.Perm.finitary A` on `ArrowCarrier C`. -/
instance ArrowCarrier.instMulAction {C : NPropObj.{u, v} A} :
    MulAction ↥(Equiv.Perm.finitary A) (ArrowCarrier C) where
  one_smul x := ArrowCarrier.ext (one_smul _ x.dom) (one_smul _ x.cod) (C.permAct_one x.hom)
  mul_smul π σ x :=
    ArrowCarrier.ext (mul_smul π σ x.dom) (mul_smul π σ x.cod) (C.permAct_mul π σ x.hom)

/-- The union `x.dom ∪ x.cod` supports `x` in `ArrowCarrier C`. -/
theorem supports_arrowCarrier (x : ArrowCarrier C) :
    Nominal.Supports ((x.dom ∪ x.cod : Finset A) : Set A) x := by
  intro π hπ
  have hfix : ∀ a ∈ x.dom ∪ x.cod, (π : Equiv.Perm A) a = a := fun a ha ↦
    Nominal.mem_pfix_iff.mp hπ a ha
  exact ArrowCarrier.ext
    (smul_eq_self_of_fixes fun a ha ↦ hfix a (Finset.mem_union_left x.cod ha))
    (smul_eq_self_of_fixes fun a ha ↦ hfix a (Finset.mem_union_right x.dom ha))
    (C.permAct_eq_of_fixes x.hom hfix)

/-- Every nominal PROP yields a nominal set of bundled arrows `ArrowCarrier C`. -/
instance ArrowCarrier.instNominalSet {C : NPropObj.{u, v} A} :
    Nominal.NominalSet A (ArrowCarrier C) where
  exists_finite_supports x :=
    ⟨((x.dom ∪ x.cod : Finset A) : Set A), (x.dom ∪ x.cod).finite_toSet, supports_arrowCarrier C x⟩

/-- Over an infinite atom type `A`, the least finite support of `x : ArrowCarrier C` is
`x.dom ∪ x.cod`. -/
@[simp]
theorem supp_arrowCarrier [Infinite A] (x : ArrowCarrier C) :
    Nominal.supp A x = ((x.dom ∪ x.cod : Finset A) : Set A) := by
  refine Set.Subset.antisymm
    (Nominal.supp_subset_of_supports (x.dom ∪ x.cod).finite_toSet (supports_arrowCarrier C x)) ?_
  let proj : ArrowCarrier C → Finset A × Finset A := fun y ↦ (y.dom, y.cod)
  have hproj : Nominal.IsEquivariant A proj := fun _ _ ↦ rfl
  have hsub : Nominal.supp A (proj x) ⊆ Nominal.supp A x :=
    Nominal.IsEquivariant.supp_subset hproj x
  have hsupp : Nominal.supp A (proj x) = ((x.dom ∪ x.cod : Finset A) : Set A) := by
    simp only [proj, Nominal.supp_prod, Nominal.supp_finset, Finset.coe_union]
  rwa [hsupp] at hsub

end DerivedAPI

end NPropObj

/-! ### Morphisms and category structure on nominal PROPs -/

/-- A morphism of nominal PROPs preserving identities, composition, disjoint tensor, and
renamings. -/
@[ext]
structure NPropHom {A : Type u} [DecidableEq A] (C D : NPropObj.{u, v} A) :
    Type (max u v) where
  /-- Action on morphisms `C.Hom X Y → D.Hom X Y`. -/
  map {X Y : Finset A} : C.Hom X Y → D.Hom X Y
  /-- Preservation of identities. -/
  map_id (X : Finset A) : map (C.id X) = D.id X
  /-- Preservation of diagrammatic composition. -/
  map_comp {X Y Z : Finset A} (f : C.Hom X Y) (g : C.Hom Y Z) :
    map (C.comp f g) = D.comp (map f) (map g)
  /-- Preservation of disjoint parallel product. -/
  map_tensor {X₁ Y₁ X₂ Y₂ : Finset A} (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    map (C.tensor hX hY f g) = D.tensor hX hY (map f) (map g)
  /-- Preservation of bijection renamings. -/
  map_rename {X Y : Finset A} (e : ↥X ≃ ↥Y) :
    map (C.rename e) = D.rename e

attribute [simp] NPropHom.map_id NPropHom.map_comp NPropHom.map_tensor NPropHom.map_rename

namespace NPropHom

section API

variable {A : Type u} [DecidableEq A]

/-- Identity morphism of nominal PROPs. -/
@[expose]
def id (C : NPropObj.{u, v} A) : NPropHom C C where
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_tensor _ _ _ _ := rfl
  map_rename _ := rfl

/-- Definitional unfolding of `NPropHom.id`. -/
theorem id_def (C : NPropObj.{u, v} A) :
    NPropHom.id C =
      ⟨fun f ↦ f, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

/-- Application of the identity nominal PROP morphism. -/
@[simp]
theorem id_map (C : NPropObj.{u, v} A) {X Y : Finset A} (f : C.Hom X Y) :
    (NPropHom.id C).map f = f :=
  rfl

/-- Composition of nominal PROP morphisms. -/
@[expose]
def comp {C D E : NPropObj.{u, v} A} (F : NPropHom C D) (G : NPropHom D E) :
    NPropHom C E where
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]
  map_tensor hX hY f g := by rw [F.map_tensor, G.map_tensor]
  map_rename e := by rw [F.map_rename, G.map_rename]

/-- Definitional unfolding of `NPropHom.comp`. -/
theorem comp_def {C D E : NPropObj.{u, v} A} (F : NPropHom C D) (G : NPropHom D E)
    {X Y : Finset A} (f : C.Hom X Y) :
    (NPropHom.comp F G).map f = G.map (F.map f) :=
  rfl

/-- Application of a composite nominal PROP morphism. -/
@[simp]
theorem comp_map {C D E : NPropObj.{u, v} A} (F : NPropHom C D) (G : NPropHom D E)
    {X Y : Finset A} (f : C.Hom X Y) :
    (NPropHom.comp F G).map f = G.map (F.map f) :=
  rfl

/-- Nominal PROP morphisms commute with `castMor` transport. -/
@[simp]
theorem map_castMor {C D : NPropObj.{u, v} A} (F : NPropHom C D) {X X' Y Y' : Finset A}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) :
    F.map (NPropObj.castMor hX hY f) = NPropObj.castMor hX hY (F.map f) := by
  subst hX; subst hY; rfl

/-- Nominal PROP morphisms preserve singleton renamings. -/
@[simp]
theorem map_delta {C D : NPropObj.{u, v} A} (F : NPropHom C D) (a b : A) :
    F.map (C.delta a b) = D.delta a b :=
  F.map_rename _

/-- Nominal PROP morphisms preserve forward permutation renamings. -/
@[simp]
theorem map_permRen {C D : NPropObj.{u, v} A} (F : NPropHom C D)
    (π : ↥(Equiv.Perm.finitary A)) (X : Finset A) :
    F.map (C.permRen π X) = D.permRen π X :=
  F.map_rename _

/-- Nominal PROP morphisms preserve backward permutation renamings. -/
@[simp]
theorem map_permRenInv {C D : NPropObj.{u, v} A} (F : NPropHom C D)
    (π : ↥(Equiv.Perm.finitary A)) (X : Finset A) :
    F.map (C.permRenInv π X) = D.permRenInv π X :=
  F.map_rename _

/-- Nominal PROP morphisms are equivariant with respect to `permAct`. -/
@[simp]
theorem map_permAct {C D : NPropObj.{u, v} A} (F : NPropHom C D)
    (π : ↥(Equiv.Perm.finitary A)) {X Y : Finset A} (f : C.Hom X Y) :
    F.map (C.permAct π f) = D.permAct π (F.map f) := by
  rw [NPropObj.permAct_def, NPropObj.permAct_def, F.map_comp, F.map_comp,
    F.map_permRenInv, F.map_permRen]

end API

end NPropHom

/-- Category structure on nominal PROPs over `A`. -/
instance NPropObj.instCategory {A : Type u} [DecidableEq A] :
    Category.{max u v} (NPropObj.{u, v} A) where
  Hom C D := NPropHom C D
  id C := NPropHom.id C
  comp F G := NPropHom.comp F G
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Extensionality for morphisms in the category of nominal PROPs. -/
@[ext]
theorem NPropObj.hom_ext {A : Type u} [DecidableEq A] {C D : NPropObj.{u, v} A}
    {F G : C ⟶ D} (h : ∀ {X Y : Finset A} (f : C.Hom X Y), F.map f = G.map f) : F = G :=
  NPropHom.ext (funext fun _ ↦ funext fun _ ↦ funext fun f ↦ h f)

/-- Identity morphism in `NPropObj A` acts as the identity on hom-sets. -/
@[simp]
theorem NPropObj.id_hom_map {A : Type u} [DecidableEq A] (C : NPropObj.{u, v} A)
    {X Y : Finset A} (f : C.Hom X Y) : (𝟙 C : C ⟶ C).map f = f :=
  rfl

/-- Composition in `NPropObj A` acts by composition of maps on hom-sets. -/
@[simp]
theorem NPropObj.comp_hom_map {A : Type u} [DecidableEq A] {C D E : NPropObj.{u, v} A}
    (F : C ⟶ D) (G : D ⟶ E) {X Y : Finset A} (f : C.Hom X Y) :
    (F ≫ G).map f = G.map (F.map f) :=
  rfl

/-- Construct an isomorphism of nominal PROPs from a morphism whose components are all
bijective. -/
@[expose]
noncomputable def NPropObj.isoMk {A : Type u} [DecidableEq A] {C D : NPropObj.{u, v} A}
    (F : C ⟶ D) (hbij : ∀ X Y : Finset A, Function.Bijective (F.map (X := X) (Y := Y))) :
    C ≅ D :=
  let invMap : ∀ {X Y : Finset A}, D.Hom X Y → C.Hom X Y :=
    fun {X Y} g ↦ (Equiv.ofBijective (F.map (X := X) (Y := Y)) (hbij X Y)).symm g
  let hright : ∀ {X Y : Finset A} (g : D.Hom X Y), F.map (invMap g) = g :=
    fun {X Y} g ↦ (Equiv.ofBijective _ (hbij X Y)).apply_symm_apply g
  let hleft : ∀ {X Y : Finset A} (f : C.Hom X Y), invMap (F.map f) = f :=
    fun {X Y} f ↦ (Equiv.ofBijective _ (hbij X Y)).symm_apply_apply f
  { hom := F
    inv :=
      { map := invMap
        map_id := fun X ↦ by rw [← F.map_id X, hleft]
        map_comp := fun {X Y Z} f g ↦ (hbij X Z).1 <| by
          rw [hright, F.map_comp, hright, hright]
        map_tensor := fun {X₁ Y₁ X₂ Y₂} hX hY f g ↦ (hbij (X₁ ∪ X₂) (Y₁ ∪ Y₂)).1 <| by
          rw [hright, F.map_tensor, hright, hright]
        map_rename := fun {X Y} e ↦ by rw [← F.map_rename e, hleft] }
    hom_inv_id := NPropObj.hom_ext fun f ↦ hleft f
    inv_hom_id := NPropObj.hom_ext fun g ↦ hright g }

/-- The forward morphism of `NPropObj.isoMk F hbij` is `F`. -/
theorem NPropObj.isoMk_hom {A : Type u} [DecidableEq A] {C D : NPropObj.{u, v} A}
    (F : C ⟶ D) (hbij : ∀ X Y : Finset A, Function.Bijective (F.map (X := X) (Y := Y))) :
    (NPropObj.isoMk F hbij).hom = F :=
  rfl

/-- Evaluation of the forward morphism of `NPropObj.isoMk`. -/
@[simp]
theorem NPropObj.isoMk_hom_map {A : Type u} [DecidableEq A] {C D : NPropObj.{u, v} A}
    (F : C ⟶ D) (hbij : ∀ X Y : Finset A, Function.Bijective (F.map (X := X) (Y := Y)))
    {X Y : Finset A} (f : C.Hom X Y) :
    (NPropObj.isoMk F hbij).hom.map f = F.map f :=
  rfl

/-! ### Concrete nominal PROP of finite bijections and non-vacuity witnesses -/

namespace NPropObj

private theorem castMor_equiv_eq {A : Type u} {X X' Y Y' : Finset A}
    (hX : X = X') (hY : Y = Y') (e : ↥X ≃ ↥Y) (e' : ↥X' ≃ ↥Y')
    (h : ∀ (a : A) (ha : a ∈ X) (ha' : a ∈ X'), (e ⟨a, ha⟩).1 = (e' ⟨a, ha'⟩).1) :
    castMor (Hom := fun S T : Finset A ↦ ↥S ≃ ↥T) hX hY e = e' := by
  subst hX; subst hY
  ext ⟨a, ha⟩
  exact h a ha ha

/-- The nominal PROP of finite bijections between finite subsets of `A`. -/
@[expose]
def bijNProp (A : Type u) [DecidableEq A] : NPropObj.{u, u} A where
  Hom X Y := ↥X ≃ ↥Y
  id X := Equiv.refl ↥X
  comp e₁ e₂ := e₁.trans e₂
  id_comp e := Equiv.refl_trans e
  comp_id e := Equiv.trans_refl e
  comp_assoc e₁ e₂ e₃ := (Equiv.trans_assoc e₁ e₂ e₃).symm
  tensor hX hY e₁ e₂ := finsetDisjointUnionEquiv hX hY e₁ e₂
  tensor_id hX := finsetDisjointUnionEquiv_refl hX
  interchange hX hY hZ f₁ g₁ f₂ g₂ :=
    (finsetDisjointUnionEquiv_trans hX hY hZ f₁ g₁ f₂ g₂).symm
  tensor_empty_left {X Y} f := by
    refine castMor_equiv_eq (Finset.empty_union X) (Finset.empty_union Y) _ f
      fun a _ _ ↦ ?_
    simp [finsetDisjointUnionEquiv]
  tensor_comm {X₁ Y₁ X₂ Y₂} hX hY f g := by
    refine castMor_equiv_eq (Finset.union_comm X₁ X₂) (Finset.union_comm Y₁ Y₂) _ _
      fun a ha _ ↦ ?_
    by_cases ha₁ : a ∈ X₁
    · simp [ha₁]
    · have ha₂ : a ∈ X₂ := (Finset.mem_union.mp ha).resolve_left ha₁
      simp [ha₂]
  tensor_assoc {X₁ Y₁ X₂ Y₂ X₃ Y₃} hX₁₂ hX₁₂_₃ hX₂₃ hX₁_₂₃ hY₁₂ hY₁₂_₃ hY₂₃ hY₁_₂₃ f g h := by
    refine castMor_equiv_eq (Finset.union_assoc X₁ X₂ X₃) (Finset.union_assoc Y₁ Y₂ Y₃) _ _
      fun a ha _ ↦ ?_
    by_cases ha₁ : a ∈ X₁
    · have ha₁₂ : a ∈ X₁ ∪ X₂ := Finset.mem_union_left X₂ ha₁
      simp [ha₁, ha₁₂]
    · by_cases ha₂ : a ∈ X₂
      · have ha₁₂ : a ∈ X₁ ∪ X₂ := Finset.mem_union_right X₁ ha₂
        have ha₂₃ : a ∈ X₂ ∪ X₃ := Finset.mem_union_left X₃ ha₂
        simp [ha₂, ha₁₂, ha₂₃]
      · have ha₁₂ : a ∉ X₁ ∪ X₂ := by simp [ha₁, ha₂]
        have ha₃ : a ∈ X₃ := (Finset.mem_union.mp ha).resolve_left ha₁₂
        have ha₂₃ : a ∈ X₂ ∪ X₃ := Finset.mem_union_right X₂ ha₃
        simp [ha₃, ha₂₃]
  rename e := e
  rename_refl _ := rfl
  rename_trans _ _ := rfl
  rename_tensor _ _ _ _ := rfl

/-- Hom-set formula for `bijNProp A`. -/
theorem bijNProp_hom (A : Type u) [DecidableEq A] (X Y : Finset A) :
    (bijNProp A).Hom X Y = (↥X ≃ ↥Y) :=
  rfl

/-- Every atom type with decidable equality admits a nominal PROP. -/
theorem nonempty_nPropObj (A : Type u) [DecidableEq A] : Nonempty (NPropObj.{u, u} A) :=
  ⟨bijNProp A⟩

/-- Non-degeneracy witness for `bijNProp`: for distinct atoms `a ≠ b`, the swapped tensor of
singleton renamings `delta a b` and `delta b a` is distinct from `id ({a} ∪ {b})`. -/
theorem bijNProp_tensor_delta_ne_id {A : Type u} [DecidableEq A] {a b : A} (hab : a ≠ b) :
    castMor rfl (Finset.union_comm {b} {a})
      ((bijNProp A).tensor (Finset.disjoint_singleton.mpr hab)
        (Finset.disjoint_singleton.mpr hab.symm)
        ((bijNProp A).delta a b) ((bijNProp A).delta b a)) ≠
    (bijNProp A).id ({a} ∪ {b}) := by
  intro heq
  have ha : a ∈ ({a} : Finset A) ∪ {b} := Finset.mem_union_left {b} (Finset.mem_singleton_self a)
  have hcast : ∀ {S T T' : Finset A} (hT : T = T') (e : ↥S ≃ ↥T) (x : ↥S),
      (castMor (Hom := fun U V : Finset A ↦ ↥U ≃ ↥V) rfl hT e x).1 = (e x).1 := by
    intro S T T' hT e x
    subst hT
    rfl
  change castMor (Hom := fun U V : Finset A ↦ ↥U ≃ ↥V) rfl (Finset.union_comm {b} {a})
      ((bijNProp A).tensor (Finset.disjoint_singleton.mpr hab)
        (Finset.disjoint_singleton.mpr hab.symm)
        ((bijNProp A).delta a b) ((bijNProp A).delta b a)) =
    (bijNProp A).id ({a} ∪ {b}) at heq
  have hval := congrArg (fun (e : ↥(({a} : Finset A) ∪ {b}) ≃ ↥(({a} : Finset A) ∪ {b})) ↦
    (e ⟨a, ha⟩).1) heq
  have hstep := hcast (Finset.union_comm {b} {a})
    ((bijNProp A).tensor (Finset.disjoint_singleton.mpr hab)
      (Finset.disjoint_singleton.mpr hab.symm)
      ((bijNProp A).delta a b) ((bijNProp A).delta b a)) ⟨a, ha⟩
  have hres := hstep.symm.trans hval
  dsimp only [bijNProp, delta, singletonEquiv, finsetDisjointUnionEquiv] at hres
  simp only [Equiv.coe_fn_mk, Equiv.refl_apply, Finset.mem_singleton_self, ↓reduceDIte] at hres
  exact hab hres.symm

/-- Non-trivial support witness: over an infinite atom type `A`, the singleton renaming
`delta a b` in `bijNProp A` has least finite support `{a, b}`. -/
theorem bijNProp_delta_supp {A : Type u} [Infinite A] [DecidableEq A] (a b : A) :
    Nominal.supp A
      (⟨{a}, {b}, (bijNProp A).delta a b⟩ : ArrowCarrier (bijNProp A)) =
    (({a, b} : Finset A) : Set A) := by
  have h := supp_arrowCarrier (bijNProp A) ⟨{a}, {b}, (bijNProp A).delta a b⟩
  refine h.trans ?_
  ext x
  simp

end NPropObj

end

end CategoryTheory
