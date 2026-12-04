module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Quotient

/-!
# Finite Connected Equivariant Covers of Homogeneous Group Spaces

This module develops the group-theoretic theory of finite connected $G$-equivariant covers of a
$G$-space $O$ for an arbitrary group $G$: morphisms, equivalences, automatic bijectivity of
endomorphisms, orbit-stabilizer fiber bijections, Hom-set and automorphism group classifications,
Galois covers, coset and universal covers, equivariant fundamental groups, domination partial-order
properties, and an abstract uniqueness theorem for maximal elements in equivalence classes of
transitive relations.

All results are proved under standard Lean axioms.

## Main declarations

- `MulAction.EquivariantCover`, `MulAction.EquivariantCover.proj_surjective`: finite connected
  $G$-equivariant covers of $O$ and surjectivity onto homogeneous $G$-spaces.
- `MulAction.EquivariantCoverHom`, `MulAction.EquivariantCoverEquiv`,
  `MulAction.EquivariantCoverAut`: cover morphisms, equivalences, and automorphism group under
  composition `(f * g) x = f (g x)`.
- `MulAction.EquivariantCoverHom.bijective_of_self`, `MulAction.EquivariantCoverHom.equivOfBoth`:
  automatic bijectivity of endomorphisms and equivalence from mutual domination.
- `MulAction.EquivariantCover.fiberEquivQuotient`, `MulAction.EquivariantCoverHom.equivFixedPoints`,
  `MulAction.EquivariantCoverAut.mulEquivNormalizerQuotient`: fiber-quotient bijection, Hom-set
  classification, and $\mathrm{Aut}_G(C) \simeq N_{G_e}(G_x) / G_x$.
- `MulAction.EquivariantCover.IsGalois`, `MulAction.EquivariantCover.isGalois_iff_exists`,
  `MulAction.EquivariantCover.IsGalois.autMulEquivQuotient`: Galois covers and
  $\mathrm{Aut}_G(C) \simeq G_e / G_x$.
- `MulAction.EquivariantCover.ofSubgroup`, `MulAction.EquivariantCover.universalCover`,
  `MulAction.EquivariantCover.equivariantFundamentalGroup`: coset covers $G / H \to O$, universal
  covers $G / K \to O$ (Galois when $K \trianglelefteq G_e$), and equivariant fundamental groups
  $(G_x \cap G_e) / K$.
- `MulAction.EquivariantCover.Dominates`, `MulAction.EquivariantCover.eqvGen_maxCover_iso`,
  `MulAction.EquivariantCover.eqvGen_maxCover_unique`: cover domination order and uniqueness of
  maximal elements in equivalence classes.
- `MulAction.EquivariantCover.permFin3Cover`, `MulAction.EquivariantCover.permFin3Cover_isGalois`,
  `MulAction.EquivariantCover.card_aut_permFin3Cover`: concrete degree-2 Galois cover witness for
  $S_3$ acting on $\mathrm{Fin}\, 3$.
-/

public section

namespace MulAction

universe u v w w₁ w₂ w₃

/-! ### Equivariant Covers, Morphisms, and Equivalences -/

/-- A finite connected $G$-equivariant cover of a $G$-space $O$, consisting of a nonempty
transitive $G$-space `Carrier` and a $G$-equivariant map `proj : Carrier →[G] O` with finite
fibers. -/
structure EquivariantCover (G : Type u) (O : Type v) [Group G] [MulAction G O] :
    Type (max u v (w + 1)) where
  /-- The total space of the equivariant cover. -/
  Carrier : Type w
  /-- The group action of $G$ on the total space. -/
  [mulAction : MulAction G Carrier]
  /-- Connectedness (transitivity) of the $G$-action on the total space. -/
  [isPretransitive : IsPretransitive G Carrier]
  /-- Nonemptiness of the total space. -/
  [nonempty : Nonempty Carrier]
  /-- The $G$-equivariant covering projection onto $O$. -/
  proj : Carrier →[G] O
  /-- Finiteness of every fiber of the covering projection. -/
  finite_fiber : ∀ e : O, Finite (proj ⁻¹' {e})

attribute [instance] EquivariantCover.mulAction EquivariantCover.isPretransitive
  EquivariantCover.nonempty

/-- The covering projection of an equivariant cover onto a homogeneous $G$-space is surjective. -/
theorem EquivariantCover.proj_surjective {G : Type u} {O : Type v} [Group G] [MulAction G O]
    [IsPretransitive G O] (C : EquivariantCover.{u, v, w} G O) :
    Function.Surjective C.proj := by
  intro e
  obtain ⟨x₀⟩ := C.nonempty
  obtain ⟨g, hg⟩ := exists_smul_eq G (C.proj x₀) e
  exact ⟨g • x₀, by rw [map_smul, hg]⟩

/-- A $G$-equivariant morphism between equivariant covers of $O$ commuting with projections. -/
structure EquivariantCoverHom {G : Type u} {O : Type v} [Group G] [MulAction G O]
    (C₁ : EquivariantCover.{u, v, w₁} G O) (C₂ : EquivariantCover.{u, v, w₂} G O) where
  /-- The underlying $G$-equivariant map between total spaces. -/
  toMulActionHom : C₁.Carrier →[G] C₂.Carrier
  /-- Compatibility with the covering projections to $O$. -/
  proj_comp : ∀ x : C₁.Carrier, C₂.proj (toMulActionHom x) = C₁.proj x

namespace EquivariantCoverHom

variable {G : Type u} {O : Type v} [Group G] [MulAction G O]
variable {C₁ : EquivariantCover.{u, v, w₁} G O} {C₂ : EquivariantCover.{u, v, w₂} G O}
variable {C₃ : EquivariantCover.{u, v, w₃} G O}

/-- Morphisms of equivariant covers coerce to functions between total spaces. -/
instance instFunLike : FunLike (EquivariantCoverHom C₁ C₂) C₁.Carrier C₂.Carrier where
  coe f := f.toMulActionHom
  coe_injective f g h := by
    cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Morphisms of equivariant covers are $G$-equivariant maps. -/
instance instMulActionHomClass :
    MulActionHomClass (EquivariantCoverHom C₁ C₂) G C₁.Carrier C₂.Carrier where
  map_smulₛₗ f := f.toMulActionHom.map_smul'

/-- Coercing `f.toMulActionHom` to a function agrees with coercing `f`. -/
@[simp, grind =] theorem coe_toMulActionHom (f : EquivariantCoverHom C₁ C₂) :
    ⇑f.toMulActionHom = ⇑f := by rfl

/-- Applying `f.toMulActionHom` to `x` equals `f x`. -/
@[simp, grind =] theorem apply_toMulActionHom (f : EquivariantCoverHom C₁ C₂) (x : C₁.Carrier) :
    f.toMulActionHom x = f x := by rfl

/-- A cover morphism commutes with the covering projections. -/
@[simp, grind =] theorem proj_apply (f : EquivariantCoverHom C₁ C₂) (x : C₁.Carrier) :
    C₂.proj (f x) = C₁.proj x := f.proj_comp x

/-- Two equivariant cover morphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : EquivariantCoverHom C₁ C₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The identity morphism on an equivariant cover. -/
def id (C : EquivariantCover.{u, v, w} G O) : EquivariantCoverHom C C where
  toMulActionHom := MulActionHom.id G
  proj_comp _ := rfl

/-- Definitional characterization of `EquivariantCoverHom.id`. -/
theorem id_def (C : EquivariantCover.{u, v, w} G O) :
    id C = { toMulActionHom := MulActionHom.id G, proj_comp := fun _ ↦ rfl } := by rfl

/-- Applying the identity cover morphism returns its argument unchanged. -/
@[simp, grind =] theorem id_apply (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    id C x = x := by rfl

/-- Composition of equivariant cover morphisms. -/
def comp (g : EquivariantCoverHom C₂ C₃) (f : EquivariantCoverHom C₁ C₂) :
    EquivariantCoverHom C₁ C₃ where
  toMulActionHom := g.toMulActionHom.comp f.toMulActionHom
  proj_comp x := by change C₃.proj (g (f x)) = C₁.proj x; rw [g.proj_apply, f.proj_apply]

/-- Definitional characterization of `EquivariantCoverHom.comp`. -/
theorem comp_def (g : EquivariantCoverHom C₂ C₃) (f : EquivariantCoverHom C₁ C₂) :
    (g.comp f).toMulActionHom = g.toMulActionHom.comp f.toMulActionHom := by rfl

/-- Applying a composition of cover morphisms evaluates `f` then `g`. -/
@[simp, grind =] theorem comp_apply (g : EquivariantCoverHom C₂ C₃) (f : EquivariantCoverHom C₁ C₂)
    (x : C₁.Carrier) : g.comp f x = g (f x) := by rfl

/-- Left identity law for cover morphism composition. -/
@[simp, grind =] theorem id_comp (f : EquivariantCoverHom C₁ C₂) : (id C₂).comp f = f :=
  ext fun _ ↦ by rfl

/-- Right identity law for cover morphism composition. -/
@[simp, grind =] theorem comp_id (f : EquivariantCoverHom C₁ C₂) : f.comp (id C₁) = f :=
  ext fun _ ↦ by rfl

/-- Associativity of cover morphism composition. -/
theorem comp_assoc {C₄ : EquivariantCover.{u, v, w} G O} (h : EquivariantCoverHom C₃ C₄)
    (g : EquivariantCoverHom C₂ C₃) (f : EquivariantCoverHom C₁ C₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext fun _ ↦ by rfl

/-- Every morphism between connected equivariant covers is surjective. -/
theorem surjective (f : EquivariantCoverHom C₁ C₂) : Function.Surjective f := by
  intro y
  obtain ⟨x₀⟩ := C₁.nonempty
  obtain ⟨g, hg⟩ := exists_smul_eq G (f x₀) y
  exact ⟨g • x₀, by rw [map_smul, hg]⟩

/-- Every endomorphism of a finite connected equivariant cover is bijective. -/
theorem bijective_of_self {C : EquivariantCover.{u, v, w} G O}
    (f : EquivariantCoverHom C C) : Function.Bijective f := by
  refine ⟨?_, f.surjective⟩
  intro x₁ x₂ hfx
  let e : O := C.proj x₁
  have hx₂ : C.proj x₂ = e := by
    rw [← f.proj_apply x₂, ← hfx, f.proj_apply]
  let fFiber : (C.proj ⁻¹' {e}) → (C.proj ⁻¹' {e}) :=
    fun y ↦ ⟨f y.1, by change C.proj (f y.1) = e; rw [f.proj_apply]; exact y.2⟩
  have hsurj : Function.Surjective fFiber := by
    rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := f.surjective y
    exact ⟨⟨z, by change C.proj z = e; rw [← f.proj_apply]; exact hy⟩, rfl⟩
  have : Finite (C.proj ⁻¹' {e}) := C.finite_fiber e
  have hinj : Function.Injective fFiber := Finite.injective_iff_surjective.mpr hsurj
  exact congrArg Subtype.val (hinj (Subtype.ext hfx : fFiber ⟨x₁, rfl⟩ = fFiber ⟨x₂, hx₂⟩))

end EquivariantCoverHom

/-- A $G$-equivariant isomorphism between equivariant covers of $O$ commuting with projections. -/
structure EquivariantCoverEquiv {G : Type u} {O : Type v} [Group G] [MulAction G O]
    (C₁ : EquivariantCover.{u, v, w₁} G O) (C₂ : EquivariantCover.{u, v, w₂} G O) where
  /-- The underlying bijection between total spaces. -/
  toEquiv : C₁.Carrier ≃ C₂.Carrier
  /-- $G$-equivariance of the bijection. -/
  map_smul' : ∀ (g : G) (x : C₁.Carrier), toEquiv (g • x) = g • toEquiv x
  /-- Compatibility with the covering projections to $O$. -/
  proj_comp : ∀ x : C₁.Carrier, C₂.proj (toEquiv x) = C₁.proj x

namespace EquivariantCoverEquiv

variable {G : Type u} {O : Type v} [Group G] [MulAction G O]
variable {C₁ : EquivariantCover.{u, v, w₁} G O} {C₂ : EquivariantCover.{u, v, w₂} G O}
variable {C₃ : EquivariantCover.{u, v, w₃} G O}

/-- Equivariant cover equivalences implement `EquivLike`. -/
instance instEquivLike : EquivLike (EquivariantCoverEquiv C₁ C₂) C₁.Carrier C₂.Carrier where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h₁)

/-- Equivariant cover equivalences are $G$-equivariant. -/
instance instMulActionHomClass :
    MulActionHomClass (EquivariantCoverEquiv C₁ C₂) G C₁.Carrier C₂.Carrier where
  map_smulₛₗ e := e.map_smul'

/-- Coercing `e.toEquiv` to a function agrees with coercing `e`. -/
@[simp, grind =] theorem coe_toEquiv (e : EquivariantCoverEquiv C₁ C₂) : ⇑e.toEquiv = ⇑e := by rfl

/-- Applying `e.toEquiv` to `x` equals `e x`. -/
@[simp, grind =] theorem apply_toEquiv (e : EquivariantCoverEquiv C₁ C₂) (x : C₁.Carrier) :
    e.toEquiv x = e x := by rfl

/-- An equivariant cover equivalence commutes with the covering projections. -/
@[simp, grind =] theorem proj_apply (e : EquivariantCoverEquiv C₁ C₂) (x : C₁.Carrier) :
    C₂.proj (e x) = C₁.proj x := e.proj_comp x

/-- Two equivariant cover equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : EquivariantCoverEquiv C₁ C₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- The underlying $G$-equivariant map of a cover equivalence. -/
def toMulActionHom (e : EquivariantCoverEquiv C₁ C₂) : C₁.Carrier →[G] C₂.Carrier where
  toFun := e
  map_smul' := e.map_smul'

/-- Definitional characterization of `EquivariantCoverEquiv.toMulActionHom`. -/
theorem toMulActionHom_def (e : EquivariantCoverEquiv C₁ C₂) :
    e.toMulActionHom = { toFun := e, map_smul' := e.map_smul' } := by rfl

/-- Applying `e.toMulActionHom` evaluates `e`. -/
@[simp, grind =] theorem toMulActionHom_apply (e : EquivariantCoverEquiv C₁ C₂) (x : C₁.Carrier) :
    e.toMulActionHom x = e x := by rfl

/-- Forget the inverse of an equivariant cover equivalence to obtain a cover morphism. -/
def toHom (e : EquivariantCoverEquiv C₁ C₂) : EquivariantCoverHom C₁ C₂ where
  toMulActionHom := e.toMulActionHom
  proj_comp x := by rw [e.toMulActionHom_apply]; exact e.proj_comp x

/-- Definitional characterization of `EquivariantCoverEquiv.toHom`. -/
theorem toHom_def (e : EquivariantCoverEquiv C₁ C₂) :
    e.toHom.toMulActionHom = e.toMulActionHom := by rfl

/-- Applying `e.toHom` evaluates `e`. -/
@[simp, grind =] theorem toHom_apply (e : EquivariantCoverEquiv C₁ C₂) (x : C₁.Carrier) :
    e.toHom x = e x := by rfl

/-- The identity equivalence on an equivariant cover. -/
@[refl] def refl (C : EquivariantCover.{u, v, w} G O) : EquivariantCoverEquiv C C where
  toEquiv := Equiv.refl C.Carrier
  map_smul' _ _ := rfl
  proj_comp _ := rfl

/-- Definitional characterization of `EquivariantCoverEquiv.refl`. -/
theorem refl_def (C : EquivariantCover.{u, v, w} G O) :
    (refl C).toEquiv = Equiv.refl C.Carrier := by rfl

/-- Applying `refl C` returns its argument unchanged. -/
@[simp, grind =] theorem refl_apply (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    refl C x = x := by rfl

/-- The inverse of an equivariant cover equivalence. -/
@[symm] def symm (e : EquivariantCoverEquiv C₁ C₂) : EquivariantCoverEquiv C₂ C₁ where
  toEquiv := e.toEquiv.symm
  map_smul' g y := e.toEquiv.injective <| by
    rw [e.toEquiv.apply_symm_apply, e.map_smul', e.toEquiv.apply_symm_apply]
  proj_comp y := by
    rw [← e.proj_comp (e.toEquiv.symm y), e.toEquiv.apply_symm_apply]

/-- Definitional characterization of the underlying bijection of `e.symm`. -/
theorem symm_def (e : EquivariantCoverEquiv C₁ C₂) : e.symm.toEquiv = e.toEquiv.symm := by rfl

/-- `e.symm` is a left inverse of `e`. -/
@[simp, grind =] theorem symm_apply_apply (e : EquivariantCoverEquiv C₁ C₂) (x : C₁.Carrier) :
    e.symm (e x) = x := by
  rw [← apply_toEquiv, symm_def]; exact e.toEquiv.symm_apply_apply x

/-- `e.symm` is a right inverse of `e`. -/
@[simp, grind =] theorem apply_symm_apply (e : EquivariantCoverEquiv C₁ C₂) (y : C₂.Carrier) :
    e (e.symm y) = y := by
  rw [← apply_toEquiv, ← apply_toEquiv, symm_def]; exact e.toEquiv.apply_symm_apply y

/-- Inverting an equivariant cover equivalence twice recovers the original equivalence. -/
@[simp, grind =] theorem symm_symm (e : EquivariantCoverEquiv C₁ C₂) : e.symm.symm = e :=
  ext fun x ↦ by rw [← apply_toEquiv, symm_def, symm_def, Equiv.symm_symm, apply_toEquiv]

/-- Composition of equivariant cover equivalences (diagrammatic order: `e₁` then `e₂`). -/
@[trans] def trans (e₁ : EquivariantCoverEquiv C₁ C₂) (e₂ : EquivariantCoverEquiv C₂ C₃) :
    EquivariantCoverEquiv C₁ C₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_smul' g x := by change e₂ (e₁ (g • x)) = g • e₂ (e₁ x); rw [map_smul, map_smul]
  proj_comp x := by change C₃.proj (e₂ (e₁ x)) = C₁.proj x; rw [e₂.proj_apply, e₁.proj_apply]

/-- Definitional characterization of the underlying bijection of `e₁.trans e₂`. -/
theorem trans_def (e₁ : EquivariantCoverEquiv C₁ C₂) (e₂ : EquivariantCoverEquiv C₂ C₃) :
    (e₁.trans e₂).toEquiv = e₁.toEquiv.trans e₂.toEquiv := by rfl

/-- Applying `e₁.trans e₂` evaluates `e₁` followed by `e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : EquivariantCoverEquiv C₁ C₂)
    (e₂ : EquivariantCoverEquiv C₂ C₃) (x : C₁.Carrier) : e₁.trans e₂ x = e₂ (e₁ x) := by rfl

/-- Precomposing with `refl` leaves a cover equivalence unchanged. -/
@[simp, grind =] theorem refl_trans (e : EquivariantCoverEquiv C₁ C₂) : (refl C₁).trans e = e :=
  ext fun x ↦ by rw [trans_apply, refl_apply]

/-- Postcomposing with `refl` leaves a cover equivalence unchanged. -/
@[simp, grind =] theorem trans_refl (e : EquivariantCoverEquiv C₁ C₂) : e.trans (refl C₂) = e :=
  ext fun x ↦ by rw [trans_apply, refl_apply]

/-- Promote a bijective cover morphism to an equivariant cover equivalence. -/
noncomputable def ofBijective (f : EquivariantCoverHom C₁ C₂) (hf : Function.Bijective f) :
    EquivariantCoverEquiv C₁ C₂ where
  toEquiv := Equiv.ofBijective f hf
  map_smul' g x := map_smul f g x
  proj_comp x := f.proj_apply x

/-- Definitional characterization of `ofBijective`. -/
theorem ofBijective_def (f : EquivariantCoverHom C₁ C₂) (hf : Function.Bijective f) :
    (ofBijective f hf).toEquiv = Equiv.ofBijective f hf := by rfl

/-- Applying `ofBijective f hf` agrees with applying `f`. -/
@[simp, grind =] theorem ofBijective_apply (f : EquivariantCoverHom C₁ C₂)
    (hf : Function.Bijective f) (x : C₁.Carrier) : ofBijective f hf x = f x := by rfl

/-- Converting `ofBijective f hf` back to a cover morphism recovers `f`. -/
@[simp, grind =] theorem toHom_ofBijective (f : EquivariantCoverHom C₁ C₂)
    (hf : Function.Bijective f) : (ofBijective f hf).toHom = f :=
  EquivariantCoverHom.ext fun x ↦ by rw [toHom_apply, ofBijective_apply]

end EquivariantCoverEquiv

namespace EquivariantCoverHom

variable {G : Type u} {O : Type v} [Group G] [MulAction G O]
variable {C₁ : EquivariantCover.{u, v, w₁} G O} {C₂ : EquivariantCover.{u, v, w₂} G O}

/-- Two finite connected equivariant covers with morphisms in both directions are equivalent. -/
noncomputable def equivOfBoth (f : EquivariantCoverHom C₁ C₂) (g : EquivariantCoverHom C₂ C₁) :
    EquivariantCoverEquiv C₁ C₂ :=
  EquivariantCoverEquiv.ofBijective f
    ⟨fun _ _ h ↦ (bijective_of_self (g.comp f)).1 (by simp [h]), f.surjective⟩

/-- Definitional characterization of `equivOfBoth`. -/
theorem equivOfBoth_def (f : EquivariantCoverHom C₁ C₂) (g : EquivariantCoverHom C₂ C₁) :
    equivOfBoth f g = EquivariantCoverEquiv.ofBijective f
      ⟨fun _ _ h ↦ (bijective_of_self (g.comp f)).1 (by simp [h]), f.surjective⟩ := by rfl

/-- Applying `equivOfBoth f g` agrees with applying `f`. -/
@[simp, grind =] theorem equivOfBoth_apply (f : EquivariantCoverHom C₁ C₂)
    (g : EquivariantCoverHom C₂ C₁) (x : C₁.Carrier) : equivOfBoth f g x = f x := by rfl

end EquivariantCoverHom

/-- The automorphism group $\mathrm{Aut}_G(C)$ of an equivariant cover $C$, with multiplication
given by standard function composition `(f * g) x = f (g x)`. -/
abbrev EquivariantCoverAut {G : Type u} {O : Type v} [Group G] [MulAction G O]
    (C : EquivariantCover.{u, v, w} G O) :=
  EquivariantCoverEquiv C C

namespace EquivariantCoverAut

variable {G : Type u} {O : Type v} [Group G] [MulAction G O]
variable {C : EquivariantCover.{u, v, w} G O}

/-- Group structure on `EquivariantCoverAut C` under composition `(f * g) x = f (g x)`. -/
instance instGroup : Group (EquivariantCoverAut C) where
  mul f g := g.trans f
  one := EquivariantCoverEquiv.refl C
  inv f := f.symm
  mul_assoc f g h := EquivariantCoverEquiv.ext fun x ↦ by
    change ((h.trans g).trans f) x = (h.trans (g.trans f)) x; simp
  one_mul f := EquivariantCoverEquiv.ext fun x ↦ by
    change (f.trans (EquivariantCoverEquiv.refl C)) x = f x; simp
  mul_one f := EquivariantCoverEquiv.ext fun x ↦ by
    change ((EquivariantCoverEquiv.refl C).trans f) x = f x; simp
  inv_mul_cancel f := EquivariantCoverEquiv.ext fun x ↦ by
    change (f.trans f.symm) x = EquivariantCoverEquiv.refl C x; simp

/-- Applying the identity automorphism returns its argument unchanged. -/
@[simp, grind =] theorem one_apply (x : C.Carrier) : (1 : EquivariantCoverAut C) x = x := by
  change EquivariantCoverEquiv.refl C x = x; exact EquivariantCoverEquiv.refl_apply C x

/-- Multiplication in `EquivariantCoverAut C` acts by function composition. -/
@[simp, grind =] theorem mul_apply (f g : EquivariantCoverAut C) (x : C.Carrier) :
    (f * g) x = f (g x) := by
  change g.trans f x = f (g x); exact EquivariantCoverEquiv.trans_apply g f x

/-- Inversion in `EquivariantCoverAut C` agrees with `EquivariantCoverEquiv.symm`. -/
@[simp, grind =] theorem inv_eq_symm (f : EquivariantCoverAut C) : f⁻¹ = f.symm := by rfl

/-- Applying `f⁻¹` after `f` returns the original point. -/
@[grind =] theorem inv_apply_apply (f : EquivariantCoverAut C) (x : C.Carrier) :
    f⁻¹ (f x) = x := by rw [inv_eq_symm]; exact f.symm_apply_apply x

/-- Applying `f` after `f⁻¹` returns the original point. -/
@[grind =] theorem apply_inv_apply (f : EquivariantCoverAut C) (x : C.Carrier) :
    f (f⁻¹ x) = x := by rw [inv_eq_symm]; exact f.apply_symm_apply x

end EquivariantCoverAut

/-! ### Stabilizers, Fiber-Quotient Bijection, and Hom-Set Classification -/

namespace EquivariantCover

variable {G : Type u} {O : Type v} [Group G] [MulAction G O]

/-- The stabilizer of any point `x` in the cover is contained in the stabilizer of `C.proj x`. -/
theorem stabilizer_le_proj (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    stabilizer G x ≤ stabilizer G (C.proj x) := fun g hg ↦ by
  change g • C.proj x = C.proj x; rw [← map_smul, hg]

/-- The stabilizer of `x` regarded as a subgroup of the base stabilizer
`stabilizer G (C.proj x)`. -/
def stabilizerInBase (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    Subgroup (stabilizer G (C.proj x)) :=
  (stabilizer G x).subgroupOf (stabilizer G (C.proj x))

/-- Definitional characterization of `stabilizerInBase`. -/
theorem stabilizerInBase_def (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    C.stabilizerInBase x = (stabilizer G x).subgroupOf (stabilizer G (C.proj x)) := by rfl

/-- Membership in `C.stabilizerInBase x` is equivalent to fixing `x`. -/
@[simp, grind =] theorem mem_stabilizerInBase_iff (C : EquivariantCover.{u, v, w} G O)
    (x : C.Carrier) (g : stabilizer G (C.proj x)) :
    g ∈ C.stabilizerInBase x ↔ (g : G) • x = x := by rfl

/-- Bijection between the fiber over `C.proj x` and the coset space
`stabilizer G (C.proj x) ⧸ C.stabilizerInBase x`. -/
noncomputable def fiberEquivQuotient (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    {y : C.Carrier // C.proj y = C.proj x} ≃ stabilizer G (C.proj x) ⧸ C.stabilizerInBase x := by
  let toFiber : stabilizer G (C.proj x) ⧸ C.stabilizerInBase x →
      {y : C.Carrier // C.proj y = C.proj x} :=
    fun q ↦ Quotient.liftOn' q (fun g ↦ ⟨(g : G) • x, by rw [map_smul, g.2]⟩) <| by
      intro g₁ g₂ h
      rw [QuotientGroup.leftRel_apply] at h
      have h' : ((g₁ : G)⁻¹ * (g₂ : G)) • x = x := h
      apply Subtype.ext
      calc
        (g₁ : G) • x = (g₁ : G) • (((g₁ : G)⁻¹ * (g₂ : G)) • x) := by rw [h']
        _ = (g₂ : G) • x := by rw [← mul_smul, mul_inv_cancel_left]
  have hinj : Function.Injective toFiber := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂' q₁ q₂ (fun g₁ g₂ h ↦ ?_) hq
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    change ((g₁ : G)⁻¹ * (g₂ : G)) • x = x
    have hval : (g₁ : G) • x = (g₂ : G) • x := congrArg Subtype.val h
    rw [mul_smul, ← hval, inv_smul_smul]
  have hsurj : Function.Surjective toFiber := by
    rintro ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    exact ⟨QuotientGroup.mk ⟨g, by change g • C.proj x = C.proj x; rw [← map_smul, hy]⟩, rfl⟩
  exact (Equiv.ofBijective toFiber ⟨hinj, hsurj⟩).symm

/-- Applying `(C.fiberEquivQuotient x).symm` to a coset `⟦g⟧` yields `g • x`. -/
@[simp, grind =] theorem fiberEquivQuotient_symm_mk (C : EquivariantCover.{u, v, w} G O)
    (x : C.Carrier) (g : stabilizer G (C.proj x)) :
    ((C.fiberEquivQuotient x).symm (g : stabilizer G (C.proj x) ⧸ C.stabilizerInBase x) :
      C.Carrier) = (g : G) • x := by rfl

/-- Applying `C.fiberEquivQuotient x` to `g • x` recovers the coset of `g`. -/
@[simp, grind =] theorem fiberEquivQuotient_smul (C : EquivariantCover.{u, v, w} G O)
    (x : C.Carrier) (g : stabilizer G (C.proj x)) :
    C.fiberEquivQuotient x ⟨(g : G) • x, by rw [map_smul, g.2]⟩ =
      (g : stabilizer G (C.proj x) ⧸ C.stabilizerInBase x) := by
  apply (C.fiberEquivQuotient x).symm.injective; apply Subtype.ext; simp

/-- The coset space of `C.stabilizerInBase x` in `stabilizer G (C.proj x)` is finite. -/
instance instFiniteQuotientStabilizerInBase (C : EquivariantCover.{u, v, w} G O)
    (x : C.Carrier) : Finite (stabilizer G (C.proj x) ⧸ C.stabilizerInBase x) := by
  have : Finite {y : C.Carrier // C.proj y = C.proj x} := C.finite_fiber (C.proj x)
  exact Finite.of_equiv _ (C.fiberEquivQuotient x)

/-- The stabilizer `C.stabilizerInBase x` has finite index in `stabilizer G (C.proj x)`. -/
instance instFiniteIndexStabilizerInBase (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    (C.stabilizerInBase x).FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient

end EquivariantCover

namespace EquivariantCoverHom

variable {G : Type u} {O : Type v} [Group G] [MulAction G O]

/-- Classification of equivariant cover morphisms $C_1 \to C_2$ via points in the fiber of $C_2$
over $C_1.\mathrm{proj}(x)$ fixed by $G_x$. -/
noncomputable def equivFixedPoints
    (C₁ : EquivariantCover.{u, v, w₁} G O) (C₂ : EquivariantCover.{u, v, w₂} G O)
    (x : C₁.Carrier) :
    EquivariantCoverHom C₁ C₂ ≃
      {y : C₂.Carrier // C₂.proj y = C₁.proj x ∧ stabilizer G x ≤ stabilizer G y} where
  toFun f := ⟨f x, f.proj_apply x, fun g hg ↦ by change g • f x = f x; rw [← map_smul, hg]⟩
  invFun y :=
    let fn : C₁.Carrier → C₂.Carrier := fun z ↦ (exists_smul_eq G x z).choose • y.1
    have hfn : ∀ g : G, fn (g • x) = g • y.1 := fun g ↦ by
      dsimp only [fn]
      have hc := (exists_smul_eq G x (g • x)).choose_spec
      have hmem : g⁻¹ * (exists_smul_eq G x (g • x)).choose ∈ stabilizer G x := by
        change (g⁻¹ * (exists_smul_eq G x (g • x)).choose) • x = x
        rw [mul_smul, hc, inv_smul_smul]
      have hy : (g⁻¹ * (exists_smul_eq G x (g • x)).choose) • y.1 = y.1 := y.2.2 hmem
      calc
        (exists_smul_eq G x (g • x)).choose • y.1
            = g • ((g⁻¹ * (exists_smul_eq G x (g • x)).choose) • y.1) := by
              rw [← mul_smul, mul_inv_cancel_left]
        _ = g • y.1 := by rw [hy]
    { toMulActionHom :=
        { toFun := fn
          map_smul' := fun g z ↦ by
            obtain ⟨k, rfl⟩ := exists_smul_eq G x z
            rw [← mul_smul, hfn (g * k), hfn k, mul_smul]; rfl }
      proj_comp := fun z ↦ by
        obtain ⟨k, rfl⟩ := exists_smul_eq G x z
        change C₂.proj (fn (k • x)) = C₁.proj (k • x)
        rw [hfn k, map_smul, map_smul, y.2.1] }
  left_inv f := ext fun z ↦ by
    obtain ⟨g, rfl⟩ := exists_smul_eq G x z
    change (exists_smul_eq G x (g • x)).choose • f x = f (g • x)
    rw [← map_smul, (exists_smul_eq G x (g • x)).choose_spec]
  right_inv y := Subtype.ext (y.2.2 (exists_smul_eq G x x).choose_spec)

/-- Evaluation of `equivFixedPoints` at a cover morphism `f`. -/
@[simp, grind =] theorem equivFixedPoints_apply (C₁ : EquivariantCover.{u, v, w₁} G O)
    (C₂ : EquivariantCover.{u, v, w₂} G O) (x : C₁.Carrier) (f : EquivariantCoverHom C₁ C₂) :
    ((equivFixedPoints C₁ C₂ x f) : C₂.Carrier) = f x := by rfl

/-- Applying `(equivFixedPoints C₁ C₂ x).symm y` at the basepoint `x` yields `y.1`. -/
@[simp, grind =] theorem equivFixedPoints_symm_apply_base (C₁ : EquivariantCover.{u, v, w₁} G O)
    (C₂ : EquivariantCover.{u, v, w₂} G O) (x : C₁.Carrier)
    (y : {y : C₂.Carrier // C₂.proj y = C₁.proj x ∧ stabilizer G x ≤ stabilizer G y}) :
    (equivFixedPoints C₁ C₂ x).symm y x = y.1 :=
  congrArg Subtype.val ((equivFixedPoints C₁ C₂ x).apply_symm_apply y)

/-- Applying `(equivFixedPoints C₁ C₂ x).symm y` at `g • x` yields `g • y.1`. -/
@[grind =] theorem equivFixedPoints_symm_apply_smul (C₁ : EquivariantCover.{u, v, w₁} G O)
    (C₂ : EquivariantCover.{u, v, w₂} G O) (x : C₁.Carrier)
    (y : {y : C₂.Carrier // C₂.proj y = C₁.proj x ∧ stabilizer G x ≤ stabilizer G y}) (g : G) :
    (equivFixedPoints C₁ C₂ x).symm y (g • x) = g • y.1 := by
  rw [map_smul, equivFixedPoints_symm_apply_base]

/-- The set of equivariant cover morphisms between any two finite connected covers is finite. -/
instance finite (C₁ : EquivariantCover.{u, v, w₁} G O) (C₂ : EquivariantCover.{u, v, w₂} G O) :
    Finite (EquivariantCoverHom C₁ C₂) := by
  obtain ⟨x₀⟩ := C₁.nonempty
  have : Finite (C₂.proj ⁻¹' {C₁.proj x₀}) := C₂.finite_fiber (C₁.proj x₀)
  refine Finite.of_injective
    (fun f : EquivariantCoverHom C₁ C₂ ↦ (⟨f x₀, f.proj_apply x₀⟩ : C₂.proj ⁻¹' {C₁.proj x₀}))
    fun _ _ h ↦ (equivFixedPoints C₁ C₂ x₀).injective <| Subtype.ext <| by
      simpa only [equivFixedPoints_apply] using congrArg Subtype.val h

end EquivariantCoverHom

/-! ### Normalizers, Automorphism Group Classification, and Galois Covers -/

namespace EquivariantCover

variable {G : Type u} {O : Type v} [Group G] [MulAction G O]

/-- The normalizer of `C.stabilizerInBase x` inside `stabilizer G (C.proj x)`. -/
def normalizerInBase (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    Subgroup (stabilizer G (C.proj x)) :=
  Subgroup.normalizer (C.stabilizerInBase x : Set (stabilizer G (C.proj x)))

/-- Definitional characterization of `normalizerInBase`. -/
theorem normalizerInBase_def (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    C.normalizerInBase x =
      Subgroup.normalizer (C.stabilizerInBase x : Set (stabilizer G (C.proj x))) := by rfl

/-- Membership in `C.normalizerInBase x` characterizes elements normalizing
`C.stabilizerInBase x`. -/
@[simp, grind =] theorem mem_normalizerInBase_iff (C : EquivariantCover.{u, v, w} G O)
    (x : C.Carrier) (n : stabilizer G (C.proj x)) :
    n ∈ C.normalizerInBase x ↔
      ∀ h : stabilizer G (C.proj x),
        h ∈ C.stabilizerInBase x ↔ n * h * n⁻¹ ∈ C.stabilizerInBase x := by
  rw [normalizerInBase_def]; exact Subgroup.mem_normalizer_iff

/-- `C.stabilizerInBase x` viewed as a subgroup of its normalizer `C.normalizerInBase x`. -/
def stabilizerInNormalizer (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    Subgroup (C.normalizerInBase x) :=
  (C.stabilizerInBase x).subgroupOf (C.normalizerInBase x)

/-- Definitional characterization of `stabilizerInNormalizer`. -/
theorem stabilizerInNormalizer_def (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    C.stabilizerInNormalizer x = (C.stabilizerInBase x).subgroupOf (C.normalizerInBase x) := by rfl

/-- Membership in `C.stabilizerInNormalizer x` is equivalent to fixing `x`. -/
@[simp, grind =] theorem mem_stabilizerInNormalizer_iff (C : EquivariantCover.{u, v, w} G O)
    (x : C.Carrier) (n : C.normalizerInBase x) :
    n ∈ C.stabilizerInNormalizer x ↔ ((n : stabilizer G (C.proj x)) : G) • x = x := by rfl

/-- `C.stabilizerInNormalizer x` is a normal subgroup of `C.normalizerInBase x`. -/
instance instNormalStabilizerInNormalizer (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    (C.stabilizerInNormalizer x).Normal where
  conj_mem h hh n := ((C.mem_normalizerInBase_iff x n.1).mp n.2 h.1).mp hh

end EquivariantCover

namespace EquivariantCoverAut

variable {G : Type u} {O : Type v} [Group G] [MulAction G O]

/-- Build the deck transformation $g \cdot x \mapsto g n^{-1} \cdot x$ for $n \in N_{G_e}(G_x)$. -/
private noncomputable def normalizerToAutFun (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier)
    (n : C.normalizerInBase x) : EquivariantCoverAut C :=
  let y : {y : C.Carrier // C.proj y = C.proj x ∧ stabilizer G x ≤ stabilizer G y} :=
    ⟨((n : stabilizer G (C.proj x)) : G)⁻¹ • x,
      by rw [map_smul]; exact (stabilizer G (C.proj x)).inv_mem n.1.2,
      fun h hh ↦ by
        have hconj : ((n.1 : G) * h * (n.1 : G)⁻¹) • x = x :=
          ((C.mem_normalizerInBase_iff x n.1).mp n.2 ⟨h, C.stabilizer_le_proj x hh⟩).mp hh
        change h • ((n.1 : G)⁻¹ • x) = (n.1 : G)⁻¹ • x
        calc
          h • ((n.1 : G)⁻¹ • x)
              = (n.1 : G)⁻¹ • (((n.1 : G) * h * (n.1 : G)⁻¹) • x) := by simp [mul_smul]
          _ = (n.1 : G)⁻¹ • x := by rw [hconj]⟩
  let f := (EquivariantCoverHom.equivFixedPoints C C x).symm y
  EquivariantCoverEquiv.ofBijective f (EquivariantCoverHom.bijective_of_self f)

private theorem normalizerToAutFun_apply_smul (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier)
    (n : C.normalizerInBase x) (g : G) :
    normalizerToAutFun C x n (g • x) = (g * ((n : stabilizer G (C.proj x)) : G)⁻¹) • x := by
  dsimp only [normalizerToAutFun]
  rw [EquivariantCoverEquiv.ofBijective_apply, EquivariantCoverHom.equivFixedPoints_symm_apply_smul,
    mul_smul]

/-- The homomorphism $N_{G_e}(G_x) \to \mathrm{Aut}_G(C)$ sending $n$ to
$g \cdot x \mapsto g n^{-1} \cdot x$. -/
private noncomputable def normalizerToAut (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    C.normalizerInBase x →* EquivariantCoverAut C where
  toFun := normalizerToAutFun C x
  map_one' := EquivariantCoverEquiv.ext fun z ↦ by
    obtain ⟨g, rfl⟩ := exists_smul_eq G x z
    rw [normalizerToAutFun_apply_smul, one_apply]; simp
  map_mul' n₁ n₂ := EquivariantCoverEquiv.ext fun z ↦ by
    obtain ⟨g, rfl⟩ := exists_smul_eq G x z
    rw [mul_apply, normalizerToAutFun_apply_smul, normalizerToAutFun_apply_smul,
      normalizerToAutFun_apply_smul]; simp [mul_assoc]

private theorem ker_normalizerToAut (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    (normalizerToAut C x).ker = C.stabilizerInNormalizer x := by
  ext n
  rw [MonoidHom.mem_ker, C.mem_stabilizerInNormalizer_iff]
  constructor
  · intro hn
    have h1 : normalizerToAutFun C x n ((1 : G) • x) = x := by
      rw [one_smul]
      simpa [normalizerToAut] using DFunLike.congr_fun hn x
    rw [normalizerToAutFun_apply_smul, one_mul] at h1
    calc
      (n.1 : G) • x = (n.1 : G) • (((n.1 : G)⁻¹) • x) := by rw [h1]
      _ = x := smul_inv_smul (n.1 : G) x
  · intro hn
    refine EquivariantCoverEquiv.ext fun z ↦ ?_
    obtain ⟨g, rfl⟩ := exists_smul_eq G x z
    change normalizerToAutFun C x n (g • x) = (1 : EquivariantCoverAut C) (g • x)
    rw [normalizerToAutFun_apply_smul, one_apply, mul_smul, (stabilizer G x).inv_mem hn]

private theorem surjective_normalizerToAut (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) :
    Function.Surjective (normalizerToAut C x) := by
  intro f
  obtain ⟨g, hg⟩ := exists_smul_eq G x (f x)
  have hgBase : g ∈ stabilizer G (C.proj x) := by
    change g • C.proj x = C.proj x; rw [← map_smul, hg, f.proj_apply]
  let nBase : stabilizer G (C.proj x) := ⟨g⁻¹, (stabilizer G (C.proj x)).inv_mem hgBase⟩
  have hnNorm : nBase ∈ C.normalizerInBase x := by
    rw [C.mem_normalizerInBase_iff]
    intro h
    rw [C.mem_stabilizerInBase_iff, C.mem_stabilizerInBase_iff]
    have hmul : ((nBase * h * nBase⁻¹ : stabilizer G (C.proj x)) : G) = g⁻¹ * (h : G) * g := by
      simp [nBase]
    rw [hmul]
    refine ⟨fun hh ↦ by rw [mul_smul, mul_smul, hg, ← map_smul, hh, ← hg, inv_smul_smul],
      fun hh ↦ ?_⟩
    have h2 : f ((h : G) • x) = f x := by
      rw [map_smul, ← hg]
      calc
        (h : G) • (g • x) = g • ((g⁻¹ * (h : G) * g) • x) := by simp [mul_smul]
        _ = g • x := by rw [hh]
    exact f.toEquiv.injective h2
  refine ⟨⟨nBase, hnNorm⟩, EquivariantCoverEquiv.ext fun z ↦ ?_⟩
  obtain ⟨k, rfl⟩ := exists_smul_eq G x z
  change normalizerToAutFun C x ⟨nBase, hnNorm⟩ (k • x) = f (k • x)
  rw [normalizerToAutFun_apply_smul]
  simp [nBase, mul_smul, hg, map_smul]

/-- Group isomorphism
`EquivariantCoverAut C ≃* C.normalizerInBase x ⧸ C.stabilizerInNormalizer x`. -/
noncomputable def mulEquivNormalizerQuotient (C : EquivariantCover.{u, v, w} G O)
    (x : C.Carrier) :
    EquivariantCoverAut C ≃* (C.normalizerInBase x ⧸ C.stabilizerInNormalizer x) :=
  ((QuotientGroup.quotientMulEquivOfEq (ker_normalizerToAut C x).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (normalizerToAut C x)
      (surjective_normalizerToAut C x))).symm

/-- Action of the automorphism corresponding to a normalizer coset `⟦n⟧` on `g • x`. -/
@[grind =] theorem mulEquivNormalizerQuotient_symm_mk_smul
    (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) (n : C.normalizerInBase x) (g : G) :
    (mulEquivNormalizerQuotient C x).symm
        (n : C.normalizerInBase x ⧸ C.stabilizerInNormalizer x) (g • x) =
      (g * ((n : stabilizer G (C.proj x)) : G)⁻¹) • x := by
  change normalizerToAutFun C x n (g • x) = _
  exact normalizerToAutFun_apply_smul C x n g

/-- Action of the automorphism corresponding to a normalizer coset `⟦n⟧` on the basepoint `x`. -/
@[simp, grind =] theorem mulEquivNormalizerQuotient_symm_mk_base
    (C : EquivariantCover.{u, v, w} G O) (x : C.Carrier) (n : C.normalizerInBase x) :
    (mulEquivNormalizerQuotient C x).symm
        (n : C.normalizerInBase x ⧸ C.stabilizerInNormalizer x) x =
      ((n : stabilizer G (C.proj x)) : G)⁻¹ • x := by
  simpa using mulEquivNormalizerQuotient_symm_mk_smul C x n 1

/-- The automorphism group of any finite connected equivariant cover is finite. -/
instance finite (C : EquivariantCover.{u, v, w} G O) : Finite (EquivariantCoverAut C) :=
  Finite.of_injective (fun f : EquivariantCoverAut C ↦ f.toHom) fun _ _ h ↦
    EquivariantCoverEquiv.ext fun x ↦ DFunLike.congr_fun h x

end EquivariantCoverAut

namespace EquivariantCover

variable {G : Type u} {O : Type v} [Group G] [MulAction G O]

/-- An equivariant cover is Galois if the stabilizer of every point is normal in the stabilizer
of its projection. -/
def IsGalois (C : EquivariantCover.{u, v, w} G O) : Prop :=
  ∀ x : C.Carrier, (C.stabilizerInBase x).Normal

/-- Definitional characterization of `EquivariantCover.IsGalois`. -/
theorem isGalois_def (C : EquivariantCover.{u, v, w} G O) :
    C.IsGalois ↔ ∀ x : C.Carrier, (C.stabilizerInBase x).Normal := Iff.rfl

/-- For a Galois cover, `C.stabilizerInBase x` is normal in `stabilizer G (C.proj x)`. -/
theorem IsGalois.normal_stabilizerInBase {C : EquivariantCover.{u, v, w} G O}
    (hC : C.IsGalois) (x : C.Carrier) : (C.stabilizerInBase x).Normal :=
  (C.isGalois_def.mp hC) x

/-- An equivariant cover is Galois if and only if the stabilizer of a single point is normal in
the stabilizer of its projection. -/
theorem isGalois_iff_exists (C : EquivariantCover.{u, v, w} G O) :
    C.IsGalois ↔ ∃ x : C.Carrier, (C.stabilizerInBase x).Normal := by
  refine ⟨fun h ↦ let ⟨x₀⟩ := C.nonempty; ⟨x₀, h x₀⟩, ?_⟩
  rintro ⟨x₀, hx₀⟩ x
  obtain ⟨g, rfl⟩ := exists_smul_eq G x₀ x
  refine ⟨fun n hn k ↦ ?_⟩
  have hk₀ : g⁻¹ * (k : G) * g ∈ stabilizer G (C.proj x₀) := by
    change (g⁻¹ * (k : G) * g) • C.proj x₀ = C.proj x₀
    rw [mul_smul, mul_smul, ← map_smul, k.2, map_smul, inv_smul_smul]
  have hn₀ : g⁻¹ * (n : G) * g ∈ stabilizer G (C.proj x₀) := by
    change (g⁻¹ * (n : G) * g) • C.proj x₀ = C.proj x₀
    rw [mul_smul, mul_smul, ← map_smul, n.2, map_smul, inv_smul_smul]
  have hn₀_mem : (⟨g⁻¹ * (n : G) * g, hn₀⟩ : stabilizer G (C.proj x₀)) ∈
      C.stabilizerInBase x₀ := by
    change (g⁻¹ * (n : G) * g) • x₀ = x₀
    have hn' : (n : G) • (g • x₀) = g • x₀ := hn
    rw [mul_smul, mul_smul, hn', inv_smul_smul]
  have hconj' : (g⁻¹ * ((k : G) * (n : G) * (k : G)⁻¹) * g) • x₀ = x₀ := by
    simpa [mul_assoc] using hx₀.conj_mem ⟨g⁻¹ * (n : G) * g, hn₀⟩ hn₀_mem ⟨g⁻¹ * (k : G) * g, hk₀⟩
  change ((k : G) * (n : G) * (k : G)⁻¹) • (g • x₀) = g • x₀
  calc
    ((k : G) * (n : G) * (k : G)⁻¹) • (g • x₀)
        = g • ((g⁻¹ * ((k : G) * (n : G) * (k : G)⁻¹) * g) • x₀) := by simp [mul_smul, mul_assoc]
    _ = g • x₀ := by rw [hconj']

/-- For a Galois equivariant cover, the automorphism group is isomorphic to the quotient
`stabilizer G (C.proj x) ⧸ C.stabilizerInBase x`. -/
noncomputable def IsGalois.autMulEquivQuotient {C : EquivariantCover.{u, v, w} G O}
    (hC : C.IsGalois) (x : C.Carrier) :
    have : (C.stabilizerInBase x).Normal := hC.normal_stabilizerInBase x
    EquivariantCoverAut C ≃* (stabilizer G (C.proj x) ⧸ C.stabilizerInBase x) := by
  have : (C.stabilizerInBase x).Normal := hC.normal_stabilizerInBase x
  have htop : C.normalizerInBase x = ⊤ := by
    rw [normalizerInBase_def]; exact Subgroup.normalizer_eq_top (H := C.stabilizerInBase x)
  let eNorm : C.normalizerInBase x ≃* stabilizer G (C.proj x) :=
    (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
  have hmap : (C.stabilizerInNormalizer x).map eNorm.toMonoidHom = C.stabilizerInBase x := by
    ext g
    rw [Subgroup.mem_map]
    exact ⟨fun ⟨_, hn, h⟩ ↦ h ▸ hn, fun hg ↦ ⟨⟨g, by rw [htop]; trivial⟩, hg, rfl⟩⟩
  exact (EquivariantCoverAut.mulEquivNormalizerQuotient C x).trans
    (QuotientGroup.congr (C.stabilizerInNormalizer x) (C.stabilizerInBase x) eNorm hmap)

/-- Action of `(hC.autMulEquivQuotient x).symm ⟦g⟧` on `k • x`. -/
@[grind =] theorem IsGalois.autMulEquivQuotient_symm_mk_smul
    {C : EquivariantCover.{u, v, w} G O} (hC : C.IsGalois) (x : C.Carrier)
    [(C.stabilizerInBase x).Normal] (g : stabilizer G (C.proj x)) (k : G) :
    (hC.autMulEquivQuotient x).symm
        (g : stabilizer G (C.proj x) ⧸ C.stabilizerInBase x) (k • x) =
      (k * (g : G)⁻¹) • x := by
  have hg : g ∈ C.normalizerInBase x := by
    rw [normalizerInBase_def, Subgroup.normalizer_eq_top (H := C.stabilizerInBase x)]; trivial
  change (EquivariantCoverAut.mulEquivNormalizerQuotient C x).symm
      (QuotientGroup.mk (⟨g, hg⟩ : C.normalizerInBase x)) (k • x) = _
  exact EquivariantCoverAut.mulEquivNormalizerQuotient_symm_mk_smul C x ⟨g, hg⟩ k

/-- Action of `(hC.autMulEquivQuotient x).symm ⟦g⟧` on the basepoint `x`. -/
@[simp, grind =] theorem IsGalois.autMulEquivQuotient_symm_mk_base
    {C : EquivariantCover.{u, v, w} G O} (hC : C.IsGalois) (x : C.Carrier)
    [(C.stabilizerInBase x).Normal] (g : stabilizer G (C.proj x)) :
    (hC.autMulEquivQuotient x).symm
        (g : stabilizer G (C.proj x) ⧸ C.stabilizerInBase x) x =
      (g : G)⁻¹ • x := by
  simpa using IsGalois.autMulEquivQuotient_symm_mk_smul hC x g 1

end EquivariantCover

/-! ### Coset Cover Constructor, Universal Cover, and Equivariant Fundamental Group -/

namespace EquivariantCover

section CosetCover

variable (G : Type u) (O : Type v) [Group G] [MulAction G O]

private def ofSubgroupProj (e : O) (H : Subgroup G) (hH : H ≤ stabilizer G e) : (G ⧸ H) →[G] O where
  toFun q := Quotient.liftOn' q (fun g ↦ g • e) <| by
    intro g₁ g₂ h
    rw [QuotientGroup.leftRel_apply] at h
    have he : (g₁⁻¹ * g₂) • e = e := hH h
    calc
      g₁ • e = g₁ • ((g₁⁻¹ * g₂) • e) := by rw [he]
      _ = g₂ • e := by rw [← mul_smul, mul_inv_cancel_left]
  map_smul' g q := Quotient.inductionOn' q fun a ↦ mul_smul g a e

/-- Construct the finite connected equivariant cover $G / H \to O$ from a point $e \in O$ and a
subgroup $H \le G_e$ of finite index in $G_e$. -/
def ofSubgroup (e : O) (H : Subgroup G) (hH : H ≤ stabilizer G e)
    (hfin : (H.subgroupOf (stabilizer G e)).FiniteIndex) :
    EquivariantCover.{u, v, u} G O where
  Carrier := G ⧸ H
  mulAction := inferInstance
  isPretransitive := ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂' q₁ q₂ fun g₁ g₂ ↦
    ⟨g₂ * g₁⁻¹, by change ((g₂ * g₁⁻¹ * g₁ : G) : G ⧸ H) = (g₂ : G ⧸ H); rw [inv_mul_cancel_right]⟩⟩
  nonempty := ⟨QuotientGroup.mk 1⟩
  proj := ofSubgroupProj G O e H hH
  finite_fiber e' := by
    classical
    by_cases hne : (ofSubgroupProj G O e H hH ⁻¹' {e'}).Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      refine Quotient.inductionOn' q₀ (fun g₀ hg₀ ↦ ?_) hq₀
      have hg₀' : g₀ • e = e' := hg₀
      have : (H.subgroupOf (stabilizer G e)).FiniteIndex := hfin
      have : Finite (stabilizer G e ⧸ H.subgroupOf (stabilizer G e)) :=
        Subgroup.finite_quotient_of_finiteIndex
      let mapFib : stabilizer G e ⧸ H.subgroupOf (stabilizer G e) →
          (ofSubgroupProj G O e H hH ⁻¹' {e'}) :=
        fun q ↦ Quotient.liftOn' q (fun k ↦ ⟨((g₀ * (k : G) : G) : G ⧸ H), by
          change (g₀ * (k : G)) • e = e'; rw [mul_smul, k.2, hg₀']⟩) <| by
          intro k₁ k₂ hk
          rw [QuotientGroup.leftRel_apply] at hk
          apply Subtype.ext; apply Quotient.sound'
          rw [QuotientGroup.leftRel_apply]
          have hmul : (g₀ * (k₁ : G))⁻¹ * (g₀ * (k₂ : G)) = (k₁ : G)⁻¹ * (k₂ : G) := by
            simp [mul_assoc]
          rw [hmul]; exact hk
      refine Finite.of_surjective mapFib fun ⟨q, hq⟩ ↦ ?_
      refine Quotient.inductionOn' q (fun g hg ↦ ?_) hq
      have hg' : g • e = e' := hg
      have hk : g₀⁻¹ * g ∈ stabilizer G e := by
        change (g₀⁻¹ * g) • e = e; rw [mul_smul, hg', ← hg₀', inv_smul_smul]
      refine ⟨QuotientGroup.mk ⟨g₀⁻¹ * g, hk⟩, Subtype.ext ?_⟩
      change ((g₀ * (g₀⁻¹ * g) : G) : G ⧸ H) = (g : G ⧸ H)
      rw [mul_inv_cancel_left]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have : IsEmpty ↑(ofSubgroupProj G O e H hH ⁻¹' {e'}) := by rw [hne]; infer_instance
      infer_instance

private theorem subgroupOf_map_subtype_eq (e : O) (K : Subgroup (stabilizer G e)) :
    (K.map (stabilizer G e).subtype).subgroupOf (stabilizer G e) = K := by
  ext g; simp [Subgroup.mem_subgroupOf, Subgroup.mem_map]

/-- The universal cover attached to a finite-index subgroup $K \le G_e$, realized as
$G / K \to O$ (which is Galois whenever $K \trianglelefteq G_e$). -/
def universalCover (e : O) (K : Subgroup (stabilizer G e)) [hK : K.FiniteIndex] :
    EquivariantCover.{u, v, u} G O :=
  ofSubgroup G O e (K.map (stabilizer G e).subtype) (Subgroup.map_subtype_le K)
    (by rwa [subgroupOf_map_subtype_eq G O])

end CosetCover

variable {G : Type u} {O : Type v} [Group G] [MulAction G O]

section OfSubgroup

variable (e : O) (H : Subgroup G) (hH : H ≤ stabilizer G e)
variable (hfin : (H.subgroupOf (stabilizer G e)).FiniteIndex)

/-- The carrier of `ofSubgroup G O e H hH hfin` is the coset space `G ⧸ H`. -/
@[simp, grind =] theorem ofSubgroup_carrier :
    (ofSubgroup G O e H hH hfin).Carrier = (G ⧸ H) := by rfl

/-- Canonical quotient map `G → (ofSubgroup G O e H hH hfin).Carrier` sending `g` to `gH`. -/
def ofSubgroupMk (g : G) : (ofSubgroup G O e H hH hfin).Carrier := QuotientGroup.mk g

/-- Definitional characterization of `ofSubgroupMk` via `ofSubgroup_carrier`. -/
theorem ofSubgroupMk_def (g : G) :
    ofSubgroupMk e H hH hfin g =
      cast (ofSubgroup_carrier e H hH hfin).symm (QuotientGroup.mk g : G ⧸ H) := by rfl

/-- Two elements `g₁, g₂ : G` have the same image under `ofSubgroupMk` iff `g₁⁻¹ * g₂ ∈ H`. -/
@[simp, grind =] theorem ofSubgroupMk_eq_iff (g₁ g₂ : G) :
    ofSubgroupMk e H hH hfin g₁ = ofSubgroupMk e H hH hfin g₂ ↔ g₁⁻¹ * g₂ ∈ H := by
  change QuotientGroup.mk (s := H) g₁ = QuotientGroup.mk (s := H) g₂ ↔ g₁⁻¹ * g₂ ∈ H
  exact QuotientGroup.eq

/-- Left multiplication by `g₁` on `ofSubgroupMk ... g₂` yields `ofSubgroupMk ... (g₁ * g₂)`. -/
@[simp, grind =] theorem ofSubgroup_smul_mk (g₁ g₂ : G) :
    g₁ • ofSubgroupMk e H hH hfin g₂ = ofSubgroupMk e H hH hfin (g₁ * g₂) := by rfl

/-- Evaluating the projection of `ofSubgroup` on `ofSubgroupMk ... g` gives `g • e`. -/
@[simp, grind =] theorem ofSubgroup_proj_mk (g : G) :
    (ofSubgroup G O e H hH hfin).proj (ofSubgroupMk e H hH hfin g) = g • e := by rfl

/-- Evaluating the projection of `ofSubgroup` at `ofSubgroupMk ... 1` gives `e`. -/
@[grind =] theorem ofSubgroup_proj_one :
    (ofSubgroup G O e H hH hfin).proj (ofSubgroupMk e H hH hfin 1) = e := by
  rw [ofSubgroup_proj_mk, one_smul]

/-- The stabilizer of the identity coset `ofSubgroupMk ... 1` in `ofSubgroup` is `H`. -/
@[simp, grind =] theorem ofSubgroup_stabilizer_one :
    stabilizer G (ofSubgroupMk e H hH hfin 1) = H := by
  ext g
  rw [mem_stabilizer_iff, ofSubgroup_smul_mk, mul_one, ofSubgroupMk_eq_iff]
  simp

end OfSubgroup

/-- Definitional characterization of `universalCover`. -/
theorem universalCover_def (e : O) (K : Subgroup (stabilizer G e)) [hK : K.FiniteIndex] :
    universalCover G O e K =
      ofSubgroup G O e (K.map (stabilizer G e).subtype) (Subgroup.map_subtype_le K)
        (by rwa [subgroupOf_map_subtype_eq G O]) := by rfl

/-- Canonical quotient map `G → (universalCover G O e K).Carrier`. -/
def universalCoverMk (e : O) (K : Subgroup (stabilizer G e)) [hK : K.FiniteIndex]
    (g : G) : (universalCover G O e K).Carrier :=
  ofSubgroupMk e (K.map (stabilizer G e).subtype) (Subgroup.map_subtype_le K)
    (by rwa [subgroupOf_map_subtype_eq G O]) g

/-- Definitional characterization of `universalCoverMk` via `universalCover_def`. -/
theorem universalCoverMk_def (e : O) (K : Subgroup (stabilizer G e)) [hK : K.FiniteIndex]
    (g : G) :
    universalCoverMk e K g =
      cast (congrArg Carrier (universalCover_def e K)).symm
        (ofSubgroupMk e (K.map (stabilizer G e).subtype) (Subgroup.map_subtype_le K)
          (by rwa [subgroupOf_map_subtype_eq G O]) g) := by rfl

/-- Two elements `g₁, g₂ : G` have the same image under `universalCoverMk e K` iff
`g₁⁻¹ * g₂ ∈ K.map (stabilizer G e).subtype`. -/
@[simp, grind =] theorem universalCoverMk_eq_iff (e : O) (K : Subgroup (stabilizer G e))
    [hK : K.FiniteIndex] (g₁ g₂ : G) :
    universalCoverMk e K g₁ = universalCoverMk e K g₂ ↔
      g₁⁻¹ * g₂ ∈ K.map (stabilizer G e).subtype :=
  ofSubgroupMk_eq_iff e (K.map (stabilizer G e).subtype) (Subgroup.map_subtype_le K)
    (by rwa [subgroupOf_map_subtype_eq G O]) g₁ g₂

/-- Left multiplication by `g₁` on `universalCoverMk e K g₂` yields
`universalCoverMk e K (g₁ * g₂)`. -/
@[simp, grind =] theorem universalCover_smul_mk (e : O) (K : Subgroup (stabilizer G e))
    [hK : K.FiniteIndex] (g₁ g₂ : G) :
    g₁ • universalCoverMk e K g₂ = universalCoverMk e K (g₁ * g₂) := by rfl

/-- Canonical basepoint (identity coset) in `universalCover G O e K`. -/
def universalCoverBase (e : O) (K : Subgroup (stabilizer G e)) [hK : K.FiniteIndex] :
    (universalCover G O e K).Carrier :=
  universalCoverMk e K 1

/-- Definitional characterization of `universalCoverBase`. -/
theorem universalCoverBase_def (e : O) (K : Subgroup (stabilizer G e)) [hK : K.FiniteIndex] :
    universalCoverBase e K = universalCoverMk e K 1 := by rfl

/-- The projection of `universalCoverMk e K g` is `g • e`. -/
@[simp, grind =] theorem universalCover_proj_mk (e : O) (K : Subgroup (stabilizer G e))
    [hK : K.FiniteIndex] (g : G) :
    (universalCover G O e K).proj (universalCoverMk e K g) = g • e :=
  ofSubgroup_proj_mk e (K.map (stabilizer G e).subtype) (Subgroup.map_subtype_le K)
    (by rwa [subgroupOf_map_subtype_eq G O]) g

/-- The projection of `universalCoverBase` is `e`. -/
@[simp, grind =] theorem universalCover_proj_base (e : O) (K : Subgroup (stabilizer G e))
    [hK : K.FiniteIndex] :
    (universalCover G O e K).proj (universalCoverBase e K) = e :=
  ofSubgroup_proj_one e (K.map (stabilizer G e).subtype) (Subgroup.map_subtype_le K)
    (by rwa [subgroupOf_map_subtype_eq G O])

/-- The stabilizer of `universalCoverBase` is `K.map (stabilizer G e).subtype`. -/
@[simp, grind =] theorem universalCover_stabilizer_base (e : O) (K : Subgroup (stabilizer G e))
    [hK : K.FiniteIndex] :
    stabilizer G (universalCoverBase e K) = K.map (stabilizer G e).subtype :=
  ofSubgroup_stabilizer_one e (K.map (stabilizer G e).subtype) (Subgroup.map_subtype_le K)
    (by rwa [subgroupOf_map_subtype_eq G O])

/-- The universal cover attached to a normal finite-index subgroup $K \trianglelefteq G_e$ is
Galois. -/
theorem universalCover_isGalois (e : O) (K : Subgroup (stabilizer G e))
    [hNorm : K.Normal] [K.FiniteIndex] : (universalCover G O e K).IsGalois := by
  rw [isGalois_iff_exists]
  refine ⟨universalCoverBase e K, ⟨fun n hn k ↦ ?_⟩⟩
  have hproj := universalCover_proj_base e K
  have hstab := universalCover_stabilizer_base (O := O) e K
  have hnBase : (n : G) ∈ stabilizer G e :=
    (congrArg ((n : G) • ·) hproj.symm).trans (n.2.trans hproj)
  have hkBase : (k : G) ∈ stabilizer G e :=
    (congrArg ((k : G) • ·) hproj.symm).trans (k.2.trans hproj)
  have hnK : (⟨(n : G), hnBase⟩ : stabilizer G e) ∈ K := by
    have hn' : (n : G) ∈ K.map (stabilizer G e).subtype := by rw [← hstab]; exact hn
    rcases hn' with ⟨m, hm, hmeq⟩
    have : m = ⟨(n : G), hnBase⟩ := Subtype.ext hmeq
    rwa [← this]
  have hconj := hNorm.conj_mem ⟨(n : G), hnBase⟩ hnK ⟨(k : G), hkBase⟩
  change ((k * n * k⁻¹ : stabilizer G ((universalCover G O e K).proj (universalCoverBase e K))) : G)
    ∈ stabilizer G (universalCoverBase e K)
  rw [hstab]
  exact ⟨⟨(k : G), hkBase⟩ * ⟨(n : G), hnBase⟩ * ⟨(k : G), hkBase⟩⁻¹, hconj, rfl⟩

/-- The universal cover attached to $K \le G_e$ dominates every cover having a point
over $e$ whose stabilizer contains $K$. -/
theorem universalCover_dominates (e : O) (K : Subgroup (stabilizer G e))
    [K.FiniteIndex] (C : EquivariantCover.{u, v, w} G O)
    (x : C.Carrier) (hx : C.proj x = e) (hK : K.map (stabilizer G e).subtype ≤ stabilizer G x) :
    Nonempty (EquivariantCoverHom (universalCover G O e K) C) :=
  ⟨(EquivariantCoverHom.equivFixedPoints (universalCover G O e K) C (universalCoverBase e K)).symm
    ⟨x, hx.trans (universalCover_proj_base e K).symm, by rwa [universalCover_stabilizer_base]⟩⟩

/-- The equivariant fundamental group $\pi_1^G(C, x; K) = (G_x \cap G_e) / K \le G_e / K$ relative
to a normal subgroup $K \trianglelefteq G_e$. -/
def equivariantFundamentalGroup (C : EquivariantCover.{u, v, w} G O)
    (e : O) (x : C.Carrier) (K : Subgroup (stabilizer G e)) [K.Normal] :
    Subgroup (stabilizer G e ⧸ K) :=
  ((stabilizer G x).subgroupOf (stabilizer G e)).map (QuotientGroup.mk' K)

/-- Definitional characterization of `equivariantFundamentalGroup`. -/
theorem equivariantFundamentalGroup_def (C : EquivariantCover.{u, v, w} G O)
    (e : O) (x : C.Carrier) (K : Subgroup (stabilizer G e)) [K.Normal] :
    C.equivariantFundamentalGroup e x K =
      ((stabilizer G x).subgroupOf (stabilizer G e)).map (QuotientGroup.mk' K) := by rfl

/-- When $K \le G_x \cap G_e$, a coset `QuotientGroup.mk' K g` lies in the equivariant fundamental
group if and only if $g$ fixes $x$. -/
@[grind =]
theorem mk'_mem_equivariantFundamentalGroup_iff (C : EquivariantCover.{u, v, w} G O)
    (e : O) (x : C.Carrier) (K : Subgroup (stabilizer G e)) [K.Normal]
    (hK : K ≤ (stabilizer G x).subgroupOf (stabilizer G e)) (g : stabilizer G e) :
    QuotientGroup.mk' K g ∈ C.equivariantFundamentalGroup e x K ↔ (g : G) • x = x := by
  rw [equivariantFundamentalGroup_def, Subgroup.mem_map]
  refine ⟨?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
  rintro ⟨a, ha, hag⟩
  have hker : a⁻¹ * g ∈ K := by
    have h1 : QuotientGroup.mk' K (a⁻¹ * g) = 1 := by rw [map_mul, map_inv, hag, inv_mul_cancel]
    rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h1
  have hprod := ((stabilizer G x).subgroupOf (stabilizer G e)).mul_mem ha (hK hker)
  rw [mul_inv_cancel_left] at hprod
  exact hprod

/-- Equivariant cover morphisms induce inclusions of equivariant fundamental groups. -/
theorem equivariantFundamentalGroup_le_of_hom
    {C₁ : EquivariantCover.{u, v, w₁} G O} {C₂ : EquivariantCover.{u, v, w₂} G O}
    (f : EquivariantCoverHom C₁ C₂) (e : O) (x : C₁.Carrier)
    (K : Subgroup (stabilizer G e)) [K.Normal] :
    C₁.equivariantFundamentalGroup e x K ≤ C₂.equivariantFundamentalGroup e (f x) K :=
  Subgroup.map_mono fun g hg ↦ by
    change (g : G) • f x = f x; rw [← map_smul]; exact congrArg f hg

/-! ### Cover Domination Order and Maximal Elements in Equivalence Classes -/

/-- A cover $C_1$ dominates $C_2$ if there exists an equivariant cover morphism $C_1 \to C_2$. -/
def Dominates (C₁ : EquivariantCover.{u, v, w₁} G O) (C₂ : EquivariantCover.{u, v, w₂} G O) :
    Prop :=
  Nonempty (EquivariantCoverHom C₁ C₂)

/-- Definitional characterization of `EquivariantCover.Dominates`. -/
theorem dominates_def (C₁ : EquivariantCover.{u, v, w₁} G O)
    (C₂ : EquivariantCover.{u, v, w₂} G O) :
    C₁.Dominates C₂ ↔ Nonempty (EquivariantCoverHom C₁ C₂) := Iff.rfl

/-- Cover domination is reflexive. -/
theorem Dominates.refl (C : EquivariantCover.{u, v, w} G O) : C.Dominates C :=
  ⟨EquivariantCoverHom.id C⟩

/-- Cover domination is transitive. -/
theorem Dominates.trans {C₁ : EquivariantCover.{u, v, w₁} G O}
    {C₂ : EquivariantCover.{u, v, w₂} G O} {C₃ : EquivariantCover.{u, v, w₃} G O}
    (h₁₂ : C₁.Dominates C₂) (h₂₃ : C₂.Dominates C₃) : C₁.Dominates C₃ :=
  let ⟨f⟩ := h₁₂; let ⟨g⟩ := h₂₃; ⟨g.comp f⟩

/-- Cover domination is antisymmetric up to equivariant cover equivalence. -/
theorem Dominates.antisymm {C₁ : EquivariantCover.{u, v, w₁} G O}
    {C₂ : EquivariantCover.{u, v, w₂} G O}
    (h₁₂ : C₁.Dominates C₂) (h₂₁ : C₂.Dominates C₁) : Nonempty (EquivariantCoverEquiv C₁ C₂) :=
  let ⟨f⟩ := h₁₂; let ⟨g⟩ := h₂₁; ⟨EquivariantCoverHom.equivOfBoth f g⟩

/-- Mutual domination of `maxCover` across any two elements in the same `Relation.EqvGen R`
equivalence class. -/
theorem eqvGen_maxCover_rel {α : Type*} (R : α → α → Prop)
    (htrans : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (maxCover : α → α) (hmax_ge : ∀ x, R (maxCover x) x)
    (hmax_dom : ∀ ⦃x y⦄, R x y → R (maxCover y) x)
    {x y : α} (hxy : Relation.EqvGen R x y) :
    R (maxCover x) (maxCover y) ∧ R (maxCover y) (maxCover x) := by
  induction hxy with
  | rel a b hab => exact ⟨hmax_dom (hmax_dom hab), hmax_dom (htrans (hmax_ge a) hab)⟩
  | refl a => exact ⟨hmax_dom (hmax_ge a), hmax_dom (hmax_ge a)⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨htrans ih₁.1 ih₂.1, htrans ih₂.2 ih₁.2⟩

/-- In any equivalence class of `Relation.EqvGen R`, the canonical maximal elements assigned to
equivalent objects are isomorphic. -/
theorem eqvGen_maxCover_iso {α : Type*} (R Iso : α → α → Prop)
    (htrans : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (maxCover : α → α) (hmax_ge : ∀ x, R (maxCover x) x)
    (hmax_dom : ∀ ⦃x y⦄, R x y → R (maxCover y) x)
    (hantisymm : ∀ ⦃x y⦄, R x y → R y x → Iso x y)
    {x y : α} (hxy : Relation.EqvGen R x y) : Iso (maxCover x) (maxCover y) :=
  let ⟨h₁, h₂⟩ := eqvGen_maxCover_rel R htrans maxCover hmax_ge hmax_dom hxy
  hantisymm h₁ h₂

/-- `maxCover x` dominates every element `y` in the `Relation.EqvGen R`-equivalence class of `x`. -/
theorem eqvGen_maxCover_dominates {α : Type*} (R : α → α → Prop)
    (htrans : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (maxCover : α → α) (hmax_ge : ∀ x, R (maxCover x) x)
    (hmax_dom : ∀ ⦃x y⦄, R x y → R (maxCover y) x)
    {x y : α} (hxy : Relation.EqvGen R x y) : R (maxCover x) y :=
  htrans (eqvGen_maxCover_rel R htrans maxCover hmax_ge hmax_dom hxy).1 (hmax_ge y)

/-- `maxCover x` is the unique (up to `Iso`) `R`-maximal element of the `Relation.EqvGen R`
equivalence class of `x`. -/
theorem eqvGen_maxCover_unique {α : Type*} (R Iso : α → α → Prop)
    (htrans : ∀ ⦃x y z⦄, R x y → R y z → R x z)
    (maxCover : α → α) (hmax_ge : ∀ x, R (maxCover x) x)
    (hmax_dom : ∀ ⦃x y⦄, R x y → R (maxCover y) x)
    (hantisymm : ∀ ⦃x y⦄, R x y → R y x → Iso x y)
    {x z : α} (hxz : Relation.EqvGen R x z)
    (hz_max : ∀ y, Relation.EqvGen R x y → R y z → R z y) : Iso z (maxCover x) := by
  have hmx_cls : Relation.EqvGen R x (maxCover x) :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (hmax_ge x))
  have hmx_z : R (maxCover x) z :=
    eqvGen_maxCover_dominates R htrans maxCover hmax_ge hmax_dom hxz
  exact hantisymm (hz_max (maxCover x) hmx_cls hmx_z) hmx_z

/-! ### Concrete Non-Trivial Witness: Degree-2 Galois Cover of `Fin 3` -/

/-- The degree-2 Galois cover $S_3 \to \mathrm{Fin}\, 3$ given by the trivial subgroup of
$\mathrm{Perm}(\mathrm{Fin}\, 3)$ over $0 \in \mathrm{Fin}\, 3$. -/
def permFin3Cover : EquivariantCover (Equiv.Perm (Fin 3)) (Fin 3) :=
  ofSubgroup (Equiv.Perm (Fin 3)) (Fin 3) (0 : Fin 3) ⊥ bot_le inferInstance

/-- Definitional characterization of `permFin3Cover`. -/
theorem permFin3Cover_def :
    permFin3Cover = ofSubgroup (Equiv.Perm (Fin 3)) (Fin 3) (0 : Fin 3) ⊥ bot_le inferInstance := by
  rfl

/-- Canonical quotient map `Equiv.Perm (Fin 3) → permFin3Cover.Carrier`. -/
def permFin3CoverMk (σ : Equiv.Perm (Fin 3)) : permFin3Cover.Carrier :=
  ofSubgroupMk (0 : Fin 3) (⊥ : Subgroup (Equiv.Perm (Fin 3))) bot_le inferInstance σ

/-- Definitional characterization of `permFin3CoverMk` via `permFin3Cover_def`. -/
theorem permFin3CoverMk_def (σ : Equiv.Perm (Fin 3)) :
    permFin3CoverMk σ =
      cast (congrArg Carrier permFin3Cover_def).symm
        (ofSubgroupMk (0 : Fin 3) (⊥ : Subgroup (Equiv.Perm (Fin 3)))
          bot_le inferInstance σ) := by rfl

/-- Two permutations have the same image under `permFin3CoverMk` iff they are equal. -/
@[simp, grind =] theorem permFin3CoverMk_eq_iff (σ₁ σ₂ : Equiv.Perm (Fin 3)) :
    permFin3CoverMk σ₁ = permFin3CoverMk σ₂ ↔ σ₁ = σ₂ := by
  change ofSubgroupMk (0 : Fin 3) (⊥ : Subgroup (Equiv.Perm (Fin 3))) bot_le inferInstance σ₁ =
    ofSubgroupMk (0 : Fin 3) (⊥ : Subgroup (Equiv.Perm (Fin 3))) bot_le inferInstance σ₂ ↔
    σ₁ = σ₂
  rw [ofSubgroupMk_eq_iff, Subgroup.mem_bot, inv_mul_eq_one, eq_comm]

/-- Left multiplication by `σ₁` on `permFin3CoverMk σ₂` yields `permFin3CoverMk (σ₁ * σ₂)`. -/
@[simp, grind =] theorem permFin3Cover_smul_mk (σ₁ σ₂ : Equiv.Perm (Fin 3)) :
    σ₁ • permFin3CoverMk σ₂ = permFin3CoverMk (σ₁ * σ₂) := by rfl

/-- Canonical basepoint of `permFin3Cover` lying over `0 : Fin 3`. -/
def permFin3CoverBase : permFin3Cover.Carrier :=
  permFin3CoverMk 1

/-- Definitional characterization of `permFin3CoverBase`. -/
theorem permFin3CoverBase_def : permFin3CoverBase = permFin3CoverMk 1 := by rfl

/-- The projection of `permFin3CoverMk σ` is `σ 0`. -/
@[simp, grind =] theorem permFin3Cover_proj_mk (σ : Equiv.Perm (Fin 3)) :
    permFin3Cover.proj (permFin3CoverMk σ) = σ 0 :=
  ofSubgroup_proj_mk (0 : Fin 3) (⊥ : Subgroup (Equiv.Perm (Fin 3))) bot_le inferInstance σ

/-- The projection of `permFin3CoverBase` is `0 : Fin 3`. -/
@[simp, grind =] theorem permFin3Cover_proj_base :
    permFin3Cover.proj permFin3CoverBase = (0 : Fin 3) :=
  ofSubgroup_proj_one (0 : Fin 3) (⊥ : Subgroup (Equiv.Perm (Fin 3))) bot_le inferInstance

/-- The stabilizer of `permFin3CoverBase` is trivial. -/
@[simp, grind =] theorem permFin3Cover_stabilizer_base :
    stabilizer (Equiv.Perm (Fin 3)) permFin3CoverBase = ⊥ :=
  ofSubgroup_stabilizer_one (0 : Fin 3) (⊥ : Subgroup (Equiv.Perm (Fin 3))) bot_le inferInstance

/-- The cover $S_3 \to \mathrm{Fin}\, 3$ is Galois. -/
theorem permFin3Cover_isGalois : permFin3Cover.IsGalois := by
  rw [isGalois_iff_exists]
  refine ⟨permFin3CoverBase, ?_⟩
  have hbot : permFin3Cover.stabilizerInBase permFin3CoverBase = ⊥ := by
    ext g; rw [stabilizerInBase_def, Subgroup.mem_subgroupOf, permFin3Cover_stabilizer_base]; simp
  rw [hbot]; infer_instance

/-- The automorphism group of the cover $S_3 \to \mathrm{Fin}\, 3$ has cardinality $2$. -/
theorem card_aut_permFin3Cover : Nat.card (EquivariantCoverAut permFin3Cover) = 2 := by
  let x₀ : permFin3Cover.Carrier := permFin3CoverBase
  have : (permFin3Cover.stabilizerInBase x₀).Normal :=
    permFin3Cover_isGalois.normal_stabilizerInBase x₀
  have hbot : permFin3Cover.stabilizerInBase x₀ = ⊥ := by
    ext g; rw [stabilizerInBase_def, Subgroup.mem_subgroupOf, permFin3Cover_stabilizer_base]; simp
  have e₁ := permFin3Cover_isGalois.autMulEquivQuotient x₀
  have e₂ := (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  rw [Nat.card_congr (e₁.trans e₂).toEquiv, permFin3Cover_proj_base]
  have e₃ : stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) ≃ {σ : Equiv.Perm (Fin 3) // σ 0 = 0} :=
    Equiv.refl _
  rw [Nat.card_congr e₃, Nat.card_eq_fintype_card]
  decide

end EquivariantCover

end MulAction
