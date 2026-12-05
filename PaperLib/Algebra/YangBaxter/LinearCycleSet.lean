module

public import PaperLib.Algebra.LeftBrace.Retraction
public import PaperLib.Algebra.YangBaxter.JacobsonRadical

import Mathlib.Algebra.Group.Ext
import Mathlib.Tactic.Abel

/-!
# Linear Cycle Sets and Equivalence with Right Braces

This module develops Rump's **linear cycle sets** (`YangBaxter.LinearCycleSet`), trivial linear
cycle sets (`YangBaxter.LinearCycleSet.IsTrivial`), bundled homomorphisms and isomorphisms
(`YangBaxter.LinearCycleSetHom`, `YangBaxter.LinearCycleSetEquiv`), automatic cycle-set and
non-degeneracy properties including surjectivity onto the permutation group
(`YangBaxter.LinearCycleSet.instCycleSet`, `YangBaxter.LinearCycleSet.instIsNondegenerate`,
`YangBaxter.LinearCycleSet.sigma_surjective_permGroup`), the inverse-action characterization
(`YangBaxter.LinearCycleSet.isLinearCycleSet_iff_sigma_symm`,
`YangBaxter.LinearCycleSet.ofSigmaSymm`), Rump's mutually inverse bijective correspondence with
right braces (`YangBaxter.RightBrace.toLinearCycleSet`, `YangBaxter.LinearCycleSet.toRightBrace`,
`YangBaxter.RightBrace.equivLinearCycleSet`, `YangBaxter.RightBraceHom.equivLinearCycleSetHom`,
`YangBaxter.RightBraceEquiv.equivLinearCycleSetEquiv`), and concrete positive and negative
witnesses. All results are proved under standard Lean axioms.

## Main declarations

- `YangBaxter.LinearCycleSet`, `YangBaxter.LinearCycleSet.IsTrivial`,
  `YangBaxter.TrivialLinearCycleSet`, `YangBaxter.LinearCycleSetHom`,
  `YangBaxter.LinearCycleSetEquiv`: linear cycle set typeclass, triviality wrapper and predicate,
  and morphisms.
- `YangBaxter.LinearCycleSet.sigma_zero_left`, `YangBaxter.LinearCycleSet.sigma_zero_right`,
  `YangBaxter.LinearCycleSet.instCycleSet`, `YangBaxter.LinearCycleSet.sigma_add_sigma_symm`,
  `YangBaxter.LinearCycleSet.sqInv`, `YangBaxter.LinearCycleSet.instIsNondegenerate`,
  `YangBaxter.LinearCycleSet.sigma_surjective_permGroup`: automatic algebraic properties,
  non-degeneracy, and surjectivity onto `YangBaxter.CycleSet.permGroup`.
- `YangBaxter.LinearCycleSet.sigma_symm_add`, `YangBaxter.LinearCycleSet.sigma_symm_sigma_symm`,
  `YangBaxter.LinearCycleSet.ofSigmaSymm`,
  `YangBaxter.LinearCycleSet.isLinearCycleSet_iff_sigma_symm`: inverse-action characterization via
  $a^b = \sigma_b^{-1}(a)$ and $a \circ b = a^b + b$.
- `YangBaxter.RightBrace.toLinearCycleSet`, `YangBaxter.LinearCycleSet.toRightBrace`,
  `YangBaxter.RightBrace.equivLinearCycleSet`, `YangBaxter.RightBraceHom.equivLinearCycleSetHom`,
  `YangBaxter.RightBraceEquiv.equivLinearCycleSetEquiv`: bijective correspondence between right
  braces and linear cycle sets.
- `YangBaxter.LinearCycleSet.exists_nontrivial_isTrivial`,
  `YangBaxter.LinearCycleSet.exists_nontrivial_finite_not_isTrivial`,
  `YangBaxter.LinearCycleSet.exists_infinite_noncommutative`,
  `YangBaxter.LinearCycleSet.not_exists_linearCycleSet_eq_intSubPos`: concrete positive and
  negative separation witnesses.
-/

@[expose] public section

namespace YangBaxter

section LinearCycleSetDefs

/-- A **linear cycle set** is an additive abelian group $(A, +)$ equipped with a family of
permutations $\sigma_x \in \mathrm{Sym}(A)$ satisfying $\sigma_x(y + z) = \sigma_x(y) + \sigma_x(z)$
and $\sigma_{x + y}(z) = \sigma_{\sigma_x(y)}(\sigma_x(z))$ for all $x, y, z \in A$. -/
class LinearCycleSet (A : Type*) extends AddCommGroup A where
  /-- The bijective left translation map $\sigma_x : A \simeq A$, $y \mapsto x \cdot y$. -/
  sigma : A → Equiv.Perm A
  /-- Additivity of each left translation: $\sigma_x(y + z) = \sigma_x(y) + \sigma_x(z)$. -/
  sigma_add : ∀ x y z : A, sigma x (y + z) = sigma x y + sigma x z
  /-- Compatibility of addition with left translation:
  $\sigma_{x + y}(z) = \sigma_{\sigma_x(y)}(\sigma_x(z))$. -/
  add_sigma : ∀ x y z : A, sigma (x + y) z = sigma (sigma x y) (sigma x z)

namespace LinearCycleSet

/-- Extensionality for `LinearCycleSet` structures on $A$. -/
@[ext] theorem ext {A : Type*} ⦃L₁ L₂ : LinearCycleSet A⦄
    (hadd : (fun a b : A ↦ @HAdd.hAdd A A A (@instHAdd A L₁.toAdd) a b) =
      (fun a b : A ↦ @HAdd.hAdd A A A (@instHAdd A L₂.toAdd) a b))
    (hsigma : ∀ x y : A, @LinearCycleSet.sigma A L₁ x y = @LinearCycleSet.sigma A L₂ x y) :
    L₁ = L₂ := by
  have h1 := AddCommGroup.ext hadd
  have h2 : @LinearCycleSet.sigma A L₁ = @LinearCycleSet.sigma A L₂ :=
    funext fun x ↦ Equiv.ext (hsigma x)
  cases L₁; cases L₂; congr

section Trivial
variable (A : Type*) [LinearCycleSet A]
/-- A linear cycle set $A$ is **trivial** if $\sigma_x(y) = y$ for all $x, y \in A$. -/
def IsTrivial : Prop := ∀ x y : A, sigma x y = y

/-- Definitional equality for `LinearCycleSet.IsTrivial`. -/
theorem isTrivial_def : IsTrivial A = (∀ x y : A, sigma x y = y) := rfl

/-- Unfolding characterization of `LinearCycleSet.IsTrivial`. -/
@[simp, grind =] theorem isTrivial_iff : IsTrivial A ↔ ∀ x y : A, sigma x y = y := Iff.rfl

/-- A linear cycle set $A$ is trivial iff every left translation $\sigma_x$ equals $1$. -/
theorem isTrivial_iff_sigma_eq_one : IsTrivial A ↔ ∀ x : A, sigma x = 1 :=
  ⟨fun h x ↦ Equiv.ext (h x), fun h x y ↦ Equiv.congr_fun (h x) y⟩
end Trivial

end LinearCycleSet

/-- Type wrapper equipping an additive commutative group $G$ with the **trivial linear**
cycle set structure in which $\sigma_x(y) = y$ for all $x, y \in G$. -/
structure TrivialLinearCycleSet (G : Type*) where
  /-- Wrap an element of $G$ into `TrivialLinearCycleSet` $G$. -/
  ofAdd ::
  /-- Extract the underlying element of $G$ from `TrivialLinearCycleSet` $G$. -/
  toAdd : G

namespace TrivialLinearCycleSet

variable {G : Type*}

/-- Extensionality for `TrivialLinearCycleSet`. -/
@[ext] theorem ext {x y : TrivialLinearCycleSet G} (h : x.toAdd = y.toAdd) : x = y := by
  cases x; cases y; cases h; rfl

variable (G) in
/-- Equivalence between `TrivialLinearCycleSet` $G$ and $G$. -/
def equiv : TrivialLinearCycleSet G ≃ G := ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (G) in
theorem equiv_def : equiv G = ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (x : TrivialLinearCycleSet G) : equiv G x = x.toAdd := rfl

@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofAdd g := rfl

instance instAddCommGroup [AddCommGroup G] : AddCommGroup (TrivialLinearCycleSet G) :=
  (equiv G).addCommGroup

@[simp, grind =] theorem toAdd_zero [AddCommGroup G] :
    (0 : TrivialLinearCycleSet G).toAdd = 0 := rfl

@[simp, grind =] theorem toAdd_add [AddCommGroup G] (x y : TrivialLinearCycleSet G) :
    (x + y).toAdd = x.toAdd + y.toAdd := rfl

@[simp, grind =] theorem toAdd_neg [AddCommGroup G] (x : TrivialLinearCycleSet G) :
    (-x).toAdd = -x.toAdd := rfl

@[simp, grind =] theorem toAdd_sub [AddCommGroup G] (x y : TrivialLinearCycleSet G) :
    (x - y).toAdd = x.toAdd - y.toAdd := rfl

/-- Any additive commutative group $G$ becomes a trivial linear cycle set with
$\sigma_x = \mathrm{id}$. -/
instance instLinearCycleSet [AddCommGroup G] : LinearCycleSet (TrivialLinearCycleSet G) where
  sigma _ := 1
  sigma_add _ _ _ := rfl
  add_sigma _ _ _ := rfl

/-- `TrivialLinearCycleSet` $G$ satisfies `LinearCycleSet.IsTrivial`. -/
theorem isTrivial [AddCommGroup G] : LinearCycleSet.IsTrivial (TrivialLinearCycleSet G) :=
  fun _ _ ↦ rfl

instance instNontrivial [Nontrivial G] : Nontrivial (TrivialLinearCycleSet G) :=
  (equiv G).symm.injective.nontrivial

instance instFintype [Fintype G] : Fintype (TrivialLinearCycleSet G) :=
  Fintype.ofEquiv G (equiv G).symm

instance instFinite [Finite G] : Finite (TrivialLinearCycleSet G) :=
  Finite.of_equiv G (equiv G).symm

end TrivialLinearCycleSet

/-- A bundled **linear cycle set homomorphism** $f : A \to B$ is an additive monoid homomorphism
satisfying $f(\sigma_x(y)) = \sigma_{f(x)}(f(y))$ for all $x, y \in A$. -/
structure LinearCycleSetHom (A B : Type*) [LinearCycleSet A] [LinearCycleSet B] extends
    A →+ B where
  /-- Preservation of left translation: $f(\sigma_x(y)) = \sigma_{f(x)}(f(y))$. -/
  map_sigma' :
    ∀ x y : A, toFun (LinearCycleSet.sigma x y) = LinearCycleSet.sigma (toFun x) (toFun y)

/-- Reinterpret a `LinearCycleSetHom` as an `AddMonoidHom`. -/
add_decl_doc LinearCycleSetHom.toAddMonoidHom

namespace LinearCycleSetHom

variable {A B C D : Type*} [LinearCycleSet A] [LinearCycleSet B] [LinearCycleSet C]
  [LinearCycleSet D]

/-- `FunLike` instance for linear cycle set homomorphisms. -/
instance instFunLike : FunLike (LinearCycleSetHom A B) A B where
  coe f := f.toFun
  coe_injective f₁ f₂ h := by cases f₁; cases f₂; congr; exact DFunLike.coe_injective h

/-- Every `LinearCycleSetHom` is an additive monoid homomorphism. -/
instance instAddMonoidHomClass : AddMonoidHomClass (LinearCycleSetHom A B) A B where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

/-- Extensionality for `LinearCycleSetHom`. -/
@[ext] theorem ext {f₁ f₂ : LinearCycleSetHom A B} (h : ∀ x : A, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

@[simp, grind =] theorem toAddMonoidHom_apply (f : LinearCycleSetHom A B) (x : A) :
    f.toAddMonoidHom x = f x := rfl

@[simp, grind =] theorem map_sigma (f : LinearCycleSetHom A B) (x y : A) :
    f (LinearCycleSet.sigma x y) = LinearCycleSet.sigma (f x) (f y) := f.map_sigma' x y

/-- Every linear cycle set homomorphism commutes with inverse left translations
$\sigma_x^{-1}$. -/
@[simp, grind =] theorem map_sigma_symm (f : LinearCycleSetHom A B) (x y : A) :
    f ((LinearCycleSet.sigma x).symm y) = (LinearCycleSet.sigma (f x)).symm (f y) :=
  (LinearCycleSet.sigma (f x)).injective
    (by rw [← f.map_sigma, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

variable (A) in
/-- The identity homomorphism of a linear cycle set $A$. -/
def id : LinearCycleSetHom A A where
  toFun a := a; map_zero' := rfl; map_add' _ _ := rfl; map_sigma' _ _ := rfl

variable (A) in
theorem id_def :
    LinearCycleSetHom.id A = ⟨AddMonoidHom.id A, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem id_apply (x : A) : LinearCycleSetHom.id A x = x := rfl

/-- Composition of linear cycle set homomorphisms $g : B \to C$ and $f : A \to B$. -/
def comp (g : LinearCycleSetHom B C) (f : LinearCycleSetHom A B) : LinearCycleSetHom A C where
  toFun a := g (f a); map_zero' := by rw [map_zero, map_zero]
  map_add' a b := by rw [map_add, map_add]
  map_sigma' x y := by rw [f.map_sigma, g.map_sigma]

theorem comp_def (g : LinearCycleSetHom B C) (f : LinearCycleSetHom A B) :
    g.comp f = ⟨g.toAddMonoidHom.comp f.toAddMonoidHom, fun x y ↦ by
      change g (f (LinearCycleSet.sigma x y)) = LinearCycleSet.sigma (g (f x)) (g (f y))
      rw [f.map_sigma, g.map_sigma]⟩ := rfl

@[simp, grind =] theorem comp_apply (g : LinearCycleSetHom B C) (f : LinearCycleSetHom A B)
    (x : A) : (g.comp f) x = g (f x) := rfl

@[simp, grind =] theorem comp_id (f : LinearCycleSetHom A B) :
    f.comp (LinearCycleSetHom.id A) = f := ext fun _ ↦ rfl

@[simp, grind =] theorem id_comp (f : LinearCycleSetHom A B) :
    (LinearCycleSetHom.id B).comp f = f := ext fun _ ↦ rfl

/-- Associativity of composition of linear cycle set homomorphisms. -/
theorem comp_assoc (h : LinearCycleSetHom C D) (g : LinearCycleSetHom B C)
    (f : LinearCycleSetHom A B) : h.comp (g.comp f) = (h.comp g).comp f := ext fun _ ↦ rfl
end LinearCycleSetHom

/-- A bundled **linear cycle set isomorphism** $e : A \simeq B$ is an additive group isomorphism
satisfying $e(\sigma_x(y)) = \sigma_{e(x)}(e(y))$ for all $x, y \in A$. -/
structure LinearCycleSetEquiv (A B : Type*) [LinearCycleSet A] [LinearCycleSet B] extends
    A ≃+ B where
  /-- Preservation of left translation: $e(\sigma_x(y)) = \sigma_{e(x)}(e(y))$. -/
  map_sigma' :
    ∀ x y : A, toFun (LinearCycleSet.sigma x y) = LinearCycleSet.sigma (toFun x) (toFun y)
/-- Reinterpret a `LinearCycleSetEquiv` as an `AddEquiv`. -/
add_decl_doc LinearCycleSetEquiv.toAddEquiv

namespace LinearCycleSetEquiv
variable {A B C : Type*} [LinearCycleSet A] [LinearCycleSet B] [LinearCycleSet C]
/-- `EquivLike` instance for linear cycle set isomorphisms. -/
instance instEquivLike : EquivLike (LinearCycleSetEquiv A B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact AddEquiv.ext (congr_fun h₁)

/-- Every `LinearCycleSetEquiv` is an additive group equivalence. -/
instance instAddEquivClass : AddEquivClass (LinearCycleSetEquiv A B) A B where
  map_add e := e.map_add'

/-- Extensionality for `LinearCycleSetEquiv`. -/
@[ext] theorem ext {e₁ e₂ : LinearCycleSetEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem toAddEquiv_apply (e : LinearCycleSetEquiv A B) (x : A) :
    e.toAddEquiv x = e x := rfl

/-- Underlying `LinearCycleSetHom` of a linear cycle set isomorphism. -/
def toLinearCycleSetHom (e : LinearCycleSetEquiv A B) : LinearCycleSetHom A B where
  toFun := e; map_zero' := map_zero e; map_add' := map_add e; map_sigma' := e.map_sigma'

theorem toLinearCycleSetHom_def (e : LinearCycleSetEquiv A B) :
    e.toLinearCycleSetHom = ⟨e.toAddEquiv.toAddMonoidHom, e.map_sigma'⟩ := rfl

@[simp, grind =] theorem toLinearCycleSetHom_apply (e : LinearCycleSetEquiv A B) (x : A) :
    e.toLinearCycleSetHom x = e x := rfl

@[simp, grind =] theorem map_sigma (e : LinearCycleSetEquiv A B) (x y : A) :
    e (LinearCycleSet.sigma x y) = LinearCycleSet.sigma (e x) (e y) := e.map_sigma' x y

@[simp, grind =] theorem map_sigma_symm (e : LinearCycleSetEquiv A B) (x y : A) :
    e ((LinearCycleSet.sigma x).symm y) = (LinearCycleSet.sigma (e x)).symm (e y) :=
  e.toLinearCycleSetHom.map_sigma_symm x y

variable (A) in
/-- Identity linear cycle set isomorphism on $A$. -/
def refl : LinearCycleSetEquiv A A where
  toAddEquiv := AddEquiv.refl A; map_sigma' _ _ := rfl

variable (A) in
theorem refl_def : LinearCycleSetEquiv.refl A = ⟨AddEquiv.refl A, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem refl_apply (x : A) : LinearCycleSetEquiv.refl A x = x := rfl

/-- Inverse of a linear cycle set isomorphism $e : A \simeq B$. -/
def symm (e : LinearCycleSetEquiv A B) : LinearCycleSetEquiv B A where
  toAddEquiv := e.toAddEquiv.symm
  map_sigma' y₁ y₂ := by
    have h := congr_arg e.invFun (e.map_sigma' (e.invFun y₁) (e.invFun y₂))
    rw [e.left_inv, e.right_inv, e.right_inv] at h; exact h.symm

theorem symm_def (e : LinearCycleSetEquiv A B) :
    e.symm = ⟨e.toAddEquiv.symm, fun y₁ y₂ ↦ by
      have h := congr_arg e.invFun (e.map_sigma' (e.invFun y₁) (e.invFun y₂))
      rw [e.left_inv, e.right_inv, e.right_inv] at h; exact h.symm⟩ := rfl

@[simp, grind =] theorem toAddEquiv_symm_apply (e : LinearCycleSetEquiv A B) (b : B) :
    e.toAddEquiv.symm b = e.symm b := rfl

@[simp, grind =] theorem refl_symm :
    (LinearCycleSetEquiv.refl A).symm = LinearCycleSetEquiv.refl A := rfl

@[simp, grind =] theorem apply_symm_apply (e : LinearCycleSetEquiv A B) (b : B) :
    e (e.symm b) = b := e.toAddEquiv.apply_symm_apply b

@[simp, grind =] theorem symm_apply_apply (e : LinearCycleSetEquiv A B) (a : A) :
    e.symm (e a) = a := e.toAddEquiv.symm_apply_apply a

@[simp, grind =] theorem symm_symm (e : LinearCycleSetEquiv A B) : e.symm.symm = e :=
  ext fun _ ↦ rfl

/-- Composition of linear cycle set isomorphisms $e_1 : A \simeq B$ and $e_2 : B \simeq C$. -/
def trans (e₁ : LinearCycleSetEquiv A B) (e₂ : LinearCycleSetEquiv B C) :
    LinearCycleSetEquiv A C where
  toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
  map_sigma' x y := (congr_arg e₂.toFun (e₁.map_sigma' x y)).trans (e₂.map_sigma' _ _)

theorem trans_def (e₁ : LinearCycleSetEquiv A B) (e₂ : LinearCycleSetEquiv B C) :
    e₁.trans e₂ = ⟨e₁.toAddEquiv.trans e₂.toAddEquiv,
      fun x y ↦ (congr_arg e₂.toFun (e₁.map_sigma' x y)).trans (e₂.map_sigma' _ _)⟩ := rfl

@[simp, grind =] theorem trans_apply (e₁ : LinearCycleSetEquiv A B) (e₂ : LinearCycleSetEquiv B C)
    (a : A) : (e₁.trans e₂) a = e₂ (e₁ a) := rfl

@[simp, grind =] theorem trans_symm_apply (e₁ : LinearCycleSetEquiv A B)
    (e₂ : LinearCycleSetEquiv B C) (c : C) : (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl
end LinearCycleSetEquiv

end LinearCycleSetDefs

section LinearCycleSetProperties

namespace LinearCycleSet

variable {A : Type*} [LinearCycleSet A]

/-- Package left translation $\sigma_x$ of a linear cycle set $A$ as an additive group
automorphism of $(A, +)$. -/
def sigmaAddEquiv (x : A) : A ≃+ A where
  toEquiv := sigma x; map_add' := sigma_add x

theorem sigmaAddEquiv_def (x : A) : sigmaAddEquiv x = ⟨sigma x, sigma_add x⟩ := rfl

@[simp, grind =] theorem sigmaAddEquiv_apply (x y : A) : sigmaAddEquiv x y = sigma x y := rfl

@[simp, grind =] theorem sigmaAddEquiv_symm_apply (x y : A) :
    (sigmaAddEquiv x).symm y = (sigma x).symm y := rfl

/-- In any linear cycle set $A$, $x \cdot 0 = 0$ for all $x \in A$. -/
@[simp, grind =] theorem sigma_zero_right (x : A) : sigma x 0 = 0 := (sigmaAddEquiv x).map_zero

/-- In any linear cycle set $A$, $x \cdot (-y) = -(x \cdot y)$ for all $x, y \in A$. -/
@[simp, grind =] theorem sigma_neg_right (x y : A) : sigma x (-y) = -(sigma x y) :=
  (sigmaAddEquiv x).map_neg y

/-- In any linear cycle set $A$, $x \cdot (y - z) = x \cdot y - x \cdot z$ for all
$x, y, z \in A$. -/
@[simp, grind =] theorem sigma_sub_right (x y z : A) :
    sigma x (y - z) = sigma x y - sigma x z :=
  (sigmaAddEquiv x).map_sub y z

/-- In any linear cycle set $A$, $0 \cdot z = z$ for all $z \in A$. -/
@[simp, grind =] theorem sigma_zero_left (z : A) : sigma (0 : A) z = z := by
  have h := add_sigma (0 : A) 0 z; rw [zero_add, sigma_zero_right] at h
  exact ((sigma (0 : A)).injective h).symm

/-- In any linear cycle set $A$, $\sigma_0 = 1$ in $\mathrm{Sym}(A)$. -/
@[grind =] theorem sigma_zero : sigma (0 : A) = 1 := Equiv.ext sigma_zero_left

/-- Inverse left translation preserves sums:
$\sigma_c^{-1}(a + b) = \sigma_c^{-1}(a) + \sigma_c^{-1}(b)$. -/
@[simp, grind =] theorem sigma_symm_add (c a b : A) :
    (sigma c).symm (a + b) = (sigma c).symm a + (sigma c).symm b :=
  (sigmaAddEquiv c).symm.map_add a b

@[simp, grind =] theorem sigma_symm_zero_right (x : A) : (sigma x).symm 0 = 0 :=
  (sigmaAddEquiv x).symm.map_zero

@[simp, grind =] theorem sigma_symm_neg_right (x y : A) :
    (sigma x).symm (-y) = -(sigma x).symm y := (sigmaAddEquiv x).symm.map_neg y

@[simp, grind =] theorem sigma_symm_sub_right (x y z : A) :
    (sigma x).symm (y - z) = (sigma x).symm y - (sigma x).symm z :=
  (sigmaAddEquiv x).symm.map_sub y z

@[simp, grind =] theorem sigma_symm_zero_left (z : A) : (sigma (0 : A)).symm z = z := by
  rw [sigma_zero]; rfl

/-- Every linear cycle set satisfies Rump's cycle identity
$\sigma_{\sigma_x(y)}(\sigma_x(z)) = \sigma_{\sigma_y(x)}(\sigma_y(z))$. -/
theorem cycle_eq (x y z : A) :
    sigma (sigma x y) (sigma x z) = sigma (sigma y x) (sigma y z) := by
  rw [← add_sigma, add_comm x y, add_sigma]

/-- Canonical `CycleSet` structure on every `LinearCycleSet`. -/
instance instCycleSet : CycleSet A where
  sigma := LinearCycleSet.sigma; cycle_eq := LinearCycleSet.cycle_eq

@[simp, grind =] theorem cycleSet_sigma_eq (x : A) :
    CycleSet.sigma x = LinearCycleSet.sigma x := rfl

/-- Composition law $\sigma_{x + \sigma_x^{-1}(y)} = \sigma_y \circ \sigma_x$ in
$\mathrm{Sym}(A)$. -/
theorem sigma_add_sigma_symm (x y : A) : sigma (x + (sigma x).symm y) = sigma y * sigma x := by
  ext z; rw [Equiv.Perm.mul_apply, add_sigma, Equiv.apply_symm_apply]

/-- Inverse composition law $\sigma_{\sigma_x^{-1}(y) + x}^{-1} =
\sigma_x^{-1} \circ \sigma_y^{-1}$ in $\mathrm{Sym}(A)$. -/
theorem sigma_symm_add_inv (x y : A) :
    (sigma ((sigma x).symm y + x))⁻¹ = (sigma x)⁻¹ * (sigma y)⁻¹ := by
  rw [add_comm ((sigma x).symm y) x, sigma_add_sigma_symm, mul_inv_rev]

/-- Inverse-action composition law $(a^b)^c = a^{b \circ c}$, i.e.,
$\sigma_c^{-1}(\sigma_b^{-1}(a)) = \sigma_{\sigma_c^{-1}(b) + c}^{-1}(a)$. -/
theorem sigma_symm_sigma_symm (a b c : A) :
    (sigma c).symm ((sigma b).symm a) = (sigma ((sigma c).symm b + c)).symm a := by
  simpa only [Equiv.Perm.inv_def, Equiv.Perm.mul_apply] using
    (Equiv.congr_fun (sigma_symm_add_inv c b) a).symm

/-- Explicit inverse $a \mapsto (-a) \cdot a$ of the squaring map $T(a) = a \cdot a$ in a linear
cycle set $A$. -/
def sqInv (a : A) : A := sigma (-a) a

theorem sqInv_def : (sqInv : A → A) = fun a ↦ sigma (-a) a := rfl

@[simp, grind =] theorem sqInv_apply (a : A) : sqInv a = sigma (-a) a := rfl

/-- Right inverse identity $T(\sigma_{-a}(a)) = a$ in any linear cycle set $A$. -/
@[grind =] theorem sqMap_sqInv (a : A) : CycleSet.sqMap A (sqInv a) = a := by
  rw [CycleSet.sqMap_apply, cycleSet_sigma_eq, sqInv_apply, ← add_sigma, neg_add_cancel,
    sigma_zero_left]

/-- Left inverse identity `sqInv (T a) = a` in any linear cycle set $A$. -/
@[grind =] theorem sqInv_sqMap (a : A) : sqInv (CycleSet.sqMap A a) = a := by
  rw [CycleSet.sqMap_apply, cycleSet_sigma_eq, sqInv_apply, ← sigma_neg_right, ← add_sigma,
    add_neg_cancel, sigma_zero_left]

variable (A) in
/-- The squaring map $x \mapsto x \cdot x$ of a linear cycle set $A$ packaged as a permutation
with explicit inverse `LinearCycleSet.sqInv`. -/
def sqPerm : Equiv.Perm A where
  toFun := CycleSet.sqMap A; invFun := sqInv
  left_inv := sqInv_sqMap; right_inv := sqMap_sqInv

variable (A) in
theorem sqPerm_def :
    sqPerm A = ⟨CycleSet.sqMap A, sqInv, sqInv_sqMap, sqMap_sqInv⟩ := rfl

@[simp, grind =] theorem sqPerm_apply (a : A) : sqPerm A a = sigma a a := rfl

@[simp, grind =] theorem sqPerm_symm_apply (a : A) : (sqPerm A).symm a = sqInv a := rfl

/-- Every linear cycle set is automatically non-degenerate regardless of cardinality. -/
instance instIsNondegenerate : CycleSet.IsNondegenerate A where
  bijective_sqMap := (sqPerm A).bijective

/-- The cycle-set squaring inverse `(CycleSet.sqEquiv A).symm a` agrees with
`LinearCycleSet.sqInv a`. -/
theorem sqEquiv_symm_apply (a : A) : (CycleSet.sqEquiv A).symm a = sqInv a :=
  (CycleSet.sqEquiv A).injective
    (by rw [Equiv.apply_symm_apply, CycleSet.sqEquiv_apply]; exact (sqMap_sqInv a).symm)

/-- In any linear cycle set $A$, $\sigma_a^{-1} = \sigma_{-(a \cdot a)}$. -/
theorem sigma_inv_eq_sigma_neg_sq (a : A) : (sigma a)⁻¹ = sigma (-(sigma a a)) := by
  apply inv_eq_of_mul_eq_one_left; ext z
  rw [Equiv.Perm.mul_apply, ← sigma_neg_right, ← add_sigma, add_neg_cancel, sigma_zero_left]; rfl

/-- In any linear cycle set $A$, the map $\sigma : A \to \mathcal{G}(A)$ is surjective onto the
permutation group `CycleSet.permGroup A`. -/
theorem sigma_surjective_permGroup :
    ∀ g ∈ CycleSet.permGroup A, ∃ a : A, sigma a = g := by
  intro g hg; rw [CycleSet.permGroup_def] at hg
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, rfl⟩; exact ⟨a, rfl⟩
  · exact ⟨0, sigma_zero⟩
  · rintro g₁ g₂ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨b + (sigma b).symm a, sigma_add_sigma_symm b a⟩
  · rintro g₁ _ ⟨a, rfl⟩; exact ⟨-(sigma a a), (sigma_inv_eq_sigma_neg_sq a).symm⟩

/-- Construct a `LinearCycleSet` structure on an additive abelian group $(A, +)$ from
permutations $\sigma_x \in \mathrm{Sym}(A)$ whose inverse action $a^b := \sigma_b^{-1}(a)$
satisfies $(a + b)^c = a^c + b^c$ and $(a^b)^c = a^{b \circ c}$ with $b \circ c := b^c + c$. -/
@[instance_reducible]
def ofSigmaSymm {A : Type*} [AddCommGroup A] (σ : A → Equiv.Perm A)
    (hadd : ∀ a b c : A, (σ c).symm (a + b) = (σ c).symm a + (σ c).symm b)
    (hact : ∀ a b c : A, (σ c).symm ((σ b).symm a) = (σ ((σ c).symm b + c)).symm a) :
    LinearCycleSet A where
  sigma := σ
  sigma_add x y z := (σ x).symm.injective (by rw [hadd, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply])
  add_sigma x y z := by
    have hz : z = (σ x).symm ((σ (σ x y)).symm (σ (σ x y) (σ x z))) := by
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [hact, Equiv.symm_apply_apply, add_comm y x] at hz
    have h2 := congr_arg (σ (x + y)) hz; rwa [Equiv.apply_symm_apply] at h2

/-- Equivalence between the linear cycle set axioms for $\sigma$ and the inverse-action axioms for
$a^b := \sigma_b^{-1}(a)$ and $a \circ b := a^b + b$. -/
theorem isLinearCycleSet_iff_sigma_symm {A : Type*} [AddCommGroup A] (σ : A → Equiv.Perm A) :
    ((∀ x y z : A, σ x (y + z) = σ x y + σ x z) ∧
      (∀ x y z : A, σ (x + y) z = σ (σ x y) (σ x z))) ↔
      ((∀ a b c : A, (σ c).symm (a + b) = (σ c).symm a + (σ c).symm b) ∧
        (∀ a b c : A, (σ c).symm ((σ b).symm a) = (σ ((σ c).symm b + c)).symm a)) := by
  constructor
  · rintro ⟨h1, h2⟩; let L : LinearCycleSet A := ⟨σ, h1, h2⟩
    exact ⟨fun a b c ↦ @sigma_symm_add A L c a b, @sigma_symm_sigma_symm A L⟩
  · rintro ⟨h1, h2⟩; let L : LinearCycleSet A := ofSigmaSymm σ h1 h2
    exact ⟨L.sigma_add, L.add_sigma⟩

end LinearCycleSet

namespace LinearCycleSetHom
variable {A B : Type*} [LinearCycleSet A] [LinearCycleSet B]
/-- Reinterpret a `LinearCycleSetHom` as a `CycleSetHom`. -/
def toCycleSetHom (f : LinearCycleSetHom A B) : CycleSetHom A B where
  toFun := f; map_sigma' := f.map_sigma'

theorem toCycleSetHom_def (f : LinearCycleSetHom A B) :
    f.toCycleSetHom = ⟨f, f.map_sigma'⟩ := rfl

@[simp, grind =] theorem toCycleSetHom_apply (f : LinearCycleSetHom A B) (x : A) :
    f.toCycleSetHom x = f x := rfl
end LinearCycleSetHom

namespace LinearCycleSetEquiv
variable {A B : Type*} [LinearCycleSet A] [LinearCycleSet B]
/-- Reinterpret a `LinearCycleSetEquiv` as a `CycleSetEquiv`. -/
def toCycleSetEquiv (e : LinearCycleSetEquiv A B) : CycleSetEquiv A B where
  toEquiv := e.toAddEquiv.toEquiv; map_sigma' := e.map_sigma'

theorem toCycleSetEquiv_def (e : LinearCycleSetEquiv A B) :
    e.toCycleSetEquiv = ⟨e.toAddEquiv.toEquiv, e.map_sigma'⟩ := rfl

@[simp, grind =] theorem toCycleSetEquiv_apply (e : LinearCycleSetEquiv A B) (x : A) :
    e.toCycleSetEquiv x = e x := rfl

@[simp, grind =] theorem toCycleSetEquiv_symm_apply (e : LinearCycleSetEquiv A B) (y : B) :
    e.toCycleSetEquiv.symm y = e.symm y := rfl
end LinearCycleSetEquiv

end LinearCycleSetProperties

section RightBraceLinearCycleSetCorrespondence

namespace RightBrace

/-- Construct the associated `LinearCycleSet` of a `RightBrace` via
$\sigma_x := (\lambda^{\mathrm{op}}_x)^{-1}$, preserving `toAddCommGroup` identically. -/
@[instance_reducible]
def toLinearCycleSet {A : Type*} (R : RightBrace A) : LinearCycleSet A where
  toAddCommGroup := R.toAddCommGroup
  sigma x := (R.lambdaOpAddEquiv x).symm.toEquiv
  sigma_add x y z := (R.lambdaOpAddEquiv x).symm.map_add y z
  add_sigma x y z := by
    let _ : RightBrace A := R
    have hxy : (lambdaOpAddEquiv x).symm y * x = x + y := by
      rw [mul_eq_lambdaOpFun_add, ← lambdaOpAddEquiv_apply x, AddEquiv.apply_symm_apply, add_comm]
    change lambdaOpFun (x + y)⁻¹ z =
      lambdaOpFun ((lambdaOpAddEquiv x).symm y)⁻¹ (lambdaOpFun x⁻¹ z)
    rw [← lambdaOpFun_mul_apply, ← mul_inv_rev, hxy]

/-- The additive group of `RightBrace.toLinearCycleSet R` is definitionally `R.toAddCommGroup`. -/
theorem toLinearCycleSet_toAddCommGroup {A : Type*} (R : RightBrace A) :
    R.toLinearCycleSet.toAddCommGroup = R.toAddCommGroup := rfl

@[simp, grind =] theorem toLinearCycleSet_sigma_apply {A : Type*} (R : RightBrace A) (x y : A) :
    @LinearCycleSet.sigma A R.toLinearCycleSet x y = (R.lambdaOpAddEquiv x).symm y := rfl

@[simp, grind =] theorem toLinearCycleSet_sigma_symm_apply {A : Type*} (R : RightBrace A)
    (x y : A) : (@LinearCycleSet.sigma A R.toLinearCycleSet x).symm y = R.lambdaOpFun x y := rfl

/-- In the linear cycle set associated to a right brace $A$,
$(x \cdot y) \cdot_{\circ} x = x + y$. -/
theorem toLinearCycleSet_sigma_mul_self {A : Type*} [R : RightBrace A] (x y : A) :
    @LinearCycleSet.sigma A R.toLinearCycleSet x y * x = x + y := by
  rw [toLinearCycleSet_sigma_apply, mul_eq_lambdaOpFun_add, ← lambdaOpAddEquiv_apply x,
    AddEquiv.apply_symm_apply, add_comm]

/-- A right brace $A$ is trivial iff its associated linear cycle set is trivial. -/
theorem isTrivial_toLinearCycleSet_iff {A : Type*} (R : RightBrace A) :
    @LinearCycleSet.IsTrivial A R.toLinearCycleSet ↔ @RightBrace.IsTrivial A R := by
  let _ : RightBrace A := R
  rw [@LinearCycleSet.isTrivial_iff A R.toLinearCycleSet, isTrivial_iff_lambdaOp_eq_one]
  refine ⟨fun h x b ↦ ?_, fun h a b ↦ ?_⟩
  · have h1 := congr_arg (lambdaOpAddEquiv x.unop) (h x.unop b)
    rw [toLinearCycleSet_sigma_apply, AddEquiv.apply_symm_apply] at h1; exact h1.symm
  · apply (lambdaOpAddEquiv a).injective
    rw [toLinearCycleSet_sigma_apply, AddEquiv.apply_symm_apply, lambdaOpAddEquiv_apply,
      lambdaOpFun_apply, ← lambdaOp_op_apply, h (MulOpposite.op a) b]

end RightBrace

namespace LinearCycleSet

/-- Construct the associated `RightBrace` of a `LinearCycleSet` via
$a \circ b := \sigma_b^{-1}(a) + b$ and $a^{-1} := \sigma_a(-a)$, preserving `toAddCommGroup`
identically. -/
@[instance_reducible]
def toRightBrace {A : Type*} (L : LinearCycleSet A) : RightBrace A :=
  let _ : LinearCycleSet A := L
  { toAddCommGroup := L.toAddCommGroup
    one := 0
    mul := fun a b ↦ (L.sigma b).symm a + b
    inv := fun a ↦ L.sigma a (-a)
    mul_assoc := fun a b c ↦ by
      change (L.sigma c).symm ((L.sigma b).symm a + b) + c =
        (L.sigma ((L.sigma c).symm b + c)).symm a + ((L.sigma c).symm b + c)
      rw [sigma_symm_add, sigma_symm_sigma_symm, add_assoc]
    one_mul := fun a ↦ by
      change (L.sigma a).symm 0 + a = a; rw [sigma_symm_zero_right, zero_add]
    mul_one := fun a ↦ by
      change (L.sigma 0).symm a + 0 = a; rw [sigma_symm_zero_left, add_zero]
    inv_mul_cancel := fun a ↦ by
      change (L.sigma a).symm (L.sigma a (-a)) + a = 0; rw [Equiv.symm_apply_apply, neg_add_cancel]
    add_mul_add_self := fun a b c ↦ by
      change (L.sigma c).symm (a + b) + c + c =
        ((L.sigma c).symm a + c) + ((L.sigma c).symm b + c)
      rw [sigma_symm_add]; abel }

/-- The additive group of `LinearCycleSet.toRightBrace L` is definitionally `L.toAddCommGroup`. -/
theorem toRightBrace_toAddCommGroup {A : Type*} (L : LinearCycleSet A) :
    L.toRightBrace.toAddCommGroup = L.toAddCommGroup := rfl

@[simp, grind =] theorem toRightBrace_mul {A : Type*} (L : LinearCycleSet A) (a b : A) :
    @HMul.hMul A A A (@instHMul A L.toRightBrace.toMul) a b =
      @HAdd.hAdd A A A (@instHAdd A L.toAdd) ((L.sigma b).symm a) b := rfl

@[grind =] theorem toRightBrace_one {A : Type*} (L : LinearCycleSet A) :
    @OfNat.ofNat A 1 (@One.toOfNat1 A L.toRightBrace.toOne) =
      @OfNat.ofNat A 0 L.toZero.toOfNat0 := rfl

@[simp, grind =] theorem toRightBrace_inv {A : Type*} (L : LinearCycleSet A) (a : A) :
    @Inv.inv A L.toRightBrace.toInv a = L.sigma a (@Neg.neg A L.toNeg a) := rfl

/-- In the right brace associated to a linear cycle set $L$, $\lambda^{\mathrm{op}}_a(b) =
\sigma_a^{-1}(b)$ for all $a, b \in A$. -/
@[simp, grind =] theorem lambdaOpFun_toRightBrace {A : Type*} (L : LinearCycleSet A) (a b : A) :
    @RightBrace.lambdaOpFun A L.toRightBrace a b = (L.sigma a).symm b := by
  let _ : LinearCycleSet A := L
  rw [@RightBrace.lambdaOpFun_apply A L.toRightBrace, toRightBrace_mul]
  exact add_sub_cancel_right ((L.sigma a).symm b) a

/-- A linear cycle set $L$ is trivial iff its associated right brace is trivial. -/
theorem isTrivial_toRightBrace_iff {A : Type*} (L : LinearCycleSet A) :
    @RightBrace.IsTrivial A L.toRightBrace ↔ @LinearCycleSet.IsTrivial A L := by
  let _ : LinearCycleSet A := L
  rw [@RightBrace.isTrivial_iff A L.toRightBrace, isTrivial_iff]
  refine ⟨fun h x y ↦ ?_, fun h a b ↦ ?_⟩
  · have h1 := congr_arg (fun z ↦ z - x) (h y x)
    rw [toRightBrace_mul, add_sub_cancel_right, add_sub_cancel_right] at h1
    exact ((Equiv.symm_apply_eq (L.sigma x)).mp h1).symm
  · rw [toRightBrace_mul, (Equiv.symm_apply_eq (L.sigma b)).mpr (h b a).symm]

/-- Passing from a linear cycle set $L$ to `L.toRightBrace` and back recovers $L$ identically. -/
@[simp] theorem toRightBrace_toLinearCycleSet {A : Type*} (L : LinearCycleSet A) :
    L.toRightBrace.toLinearCycleSet = L := by
  let _ : LinearCycleSet A := L
  refine ext rfl fun x y ↦ ?_
  rw [RightBrace.toLinearCycleSet_sigma_apply,
    @RightBrace.lambdaOpAddEquiv_symm_apply A L.toRightBrace, lambdaOpFun_toRightBrace,
    toRightBrace_inv]
  apply (L.sigma (L.sigma x (-x))).injective
  rw [Equiv.apply_symm_apply, ← L.add_sigma, add_neg_cancel, sigma_zero_left]

end LinearCycleSet

namespace RightBrace

/-- Passing from a right brace $R$ to `R.toLinearCycleSet` and back recovers $R$ identically. -/
@[simp] theorem toLinearCycleSet_toRightBrace {A : Type*} (R : RightBrace A) :
    R.toLinearCycleSet.toRightBrace = R :=
  RightBrace.ext rfl (funext fun a ↦ funext fun b ↦ (R.mul_eq_lambdaOpFun_add a b).symm)

/-- Bijective correspondence between right brace structures and linear cycle set structures
sharing a fixed additive commutative group $(A, +)$. -/
def equivLinearCycleSet (A : Type*) [AddCommGroup A] :
    {R : RightBrace A // R.toAddCommGroup = ‹AddCommGroup A›} ≃
      {L : LinearCycleSet A // L.toAddCommGroup = ‹AddCommGroup A›} where
  toFun R := ⟨R.1.toLinearCycleSet, R.2⟩
  invFun L := ⟨L.1.toRightBrace, L.2⟩
  left_inv R := Subtype.ext R.1.toLinearCycleSet_toRightBrace
  right_inv L := Subtype.ext L.1.toRightBrace_toLinearCycleSet

theorem equivLinearCycleSet_def (A : Type*) [AddCommGroup A] :
    equivLinearCycleSet A =
      ⟨fun R ↦ ⟨R.1.toLinearCycleSet, R.2⟩, fun L ↦ ⟨L.1.toRightBrace, L.2⟩,
        fun R ↦ Subtype.ext R.1.toLinearCycleSet_toRightBrace,
        fun L ↦ Subtype.ext L.1.toRightBrace_toLinearCycleSet⟩ := rfl

@[simp, grind =] theorem equivLinearCycleSet_apply {A : Type*} [AddCommGroup A]
    (R : {R : RightBrace A // R.toAddCommGroup = ‹AddCommGroup A›}) :
    equivLinearCycleSet A R = ⟨R.1.toLinearCycleSet, R.2⟩ := rfl

@[simp, grind =] theorem equivLinearCycleSet_symm_apply {A : Type*} [AddCommGroup A]
    (L : {L : LinearCycleSet A // L.toAddCommGroup = ‹AddCommGroup A›}) :
    (equivLinearCycleSet A).symm L = ⟨L.1.toRightBrace, L.2⟩ := rfl

/-- An additive homomorphism between right braces preserves circle multiplication iff it
preserves the induced linear cycle set operation. -/
theorem map_mul_iff_map_sigma {A B : Type*} [R₁ : RightBrace A] [R₂ : RightBrace B]
    (f : A →+ B) :
    (∀ a b : A, f (a * b) = f a * f b) ↔
      (∀ x y : A, f (@LinearCycleSet.sigma A R₁.toLinearCycleSet x y) =
        @LinearCycleSet.sigma B R₂.toLinearCycleSet (f x) (f y)) := by
  constructor
  · intro hmul x y
    have hlam : ∀ a b : A, f (lambdaOpFun a b) = lambdaOpFun (f a) (f b) := fun a b ↦ by
      rw [lambdaOpFun_apply, lambdaOpFun_apply, map_sub, hmul]
    rw [toLinearCycleSet_sigma_apply, toLinearCycleSet_sigma_apply]
    apply (R₂.lambdaOpAddEquiv (f x)).injective
    rw [AddEquiv.apply_symm_apply, lambdaOpAddEquiv_apply, ← hlam, ← lambdaOpAddEquiv_apply,
      AddEquiv.apply_symm_apply]
  · intro hsig a b
    have hsymm : ∀ x y : A, f ((@LinearCycleSet.sigma A R₁.toLinearCycleSet x).symm y) =
        (@LinearCycleSet.sigma B R₂.toLinearCycleSet (f x)).symm (f y) := fun x y ↦
      (@LinearCycleSet.sigma B R₂.toLinearCycleSet (f x)).injective
        (by rw [← hsig, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    rw [mul_eq_lambdaOpFun_add, mul_eq_lambdaOpFun_add, map_add,
      ← toLinearCycleSet_sigma_symm_apply R₁ b a, hsymm, toLinearCycleSet_sigma_symm_apply R₂]

end RightBrace

namespace RightBraceHom

/-- Reinterpret a `RightBraceHom` between right braces as a `LinearCycleSetHom` between their
associated linear cycle sets. -/
def toLinearCycleSetHom {A B : Type*} [R₁ : RightBrace A] [R₂ : RightBrace B]
    (f : RightBraceHom A B) :
    @LinearCycleSetHom A B R₁.toLinearCycleSet R₂.toLinearCycleSet :=
  let _ : LinearCycleSet A := R₁.toLinearCycleSet
  let _ : LinearCycleSet B := R₂.toLinearCycleSet
  { toFun := f, map_zero' := f.map_zero', map_add' := f.map_add'
    map_sigma' := (RightBrace.map_mul_iff_map_sigma f.toAddMonoidHom).mp fun a b ↦ f.map_mul a b }

theorem toLinearCycleSetHom_def {A B : Type*} [R₁ : RightBrace A] [R₂ : RightBrace B]
    (f : RightBraceHom A B) : (f.toLinearCycleSetHom : A → B) = f := rfl

@[simp, grind =] theorem toLinearCycleSetHom_apply {A B : Type*} [R₁ : RightBrace A]
    [R₂ : RightBrace B] (f : RightBraceHom A B) (a : A) : f.toLinearCycleSetHom a = f a := rfl

@[simp, grind =] theorem toLinearCycleSetHom_id (A : Type*) [R : RightBrace A] :
    (RightBraceHom.id A).toLinearCycleSetHom = @LinearCycleSetHom.id A R.toLinearCycleSet := rfl

@[simp, grind =] theorem toLinearCycleSetHom_comp {A B C : Type*}
    [R₁ : RightBrace A] [R₂ : RightBrace B] [R₃ : RightBrace C]
    (g : RightBraceHom B C) (f : RightBraceHom A B) :
    (g.comp f).toLinearCycleSetHom =
      @LinearCycleSetHom.comp A B C R₁.toLinearCycleSet R₂.toLinearCycleSet R₃.toLinearCycleSet
        g.toLinearCycleSetHom f.toLinearCycleSetHom := rfl

/-- Canonical bijection between right brace homomorphisms $A \to B$ and linear cycle set
homomorphisms between the associated linear cycle sets. -/
def equivLinearCycleSetHom {A B : Type*} [R₁ : RightBrace A] [R₂ : RightBrace B] :
    RightBraceHom A B ≃ @LinearCycleSetHom A B R₁.toLinearCycleSet R₂.toLinearCycleSet :=
  let _ : LinearCycleSet A := R₁.toLinearCycleSet
  let _ : LinearCycleSet B := R₂.toLinearCycleSet
  { toFun := RightBraceHom.toLinearCycleSetHom
    invFun := fun g ↦
      { toFun := g, map_zero' := g.map_zero', map_add' := g.map_add'
        map_one' := by
          change g (1 : A) = (1 : B)
          rw [RightBrace.one_eq_zero, RightBrace.one_eq_zero]; exact g.map_zero'
        map_mul' := (RightBrace.map_mul_iff_map_sigma g.toAddMonoidHom).mpr
          fun x y ↦ g.map_sigma' x y }
    left_inv := fun _ ↦ RightBraceHom.ext rfl
    right_inv := fun _ ↦
      @LinearCycleSetHom.ext A B R₁.toLinearCycleSet R₂.toLinearCycleSet _ _ fun _ ↦ rfl }

theorem equivLinearCycleSetHom_def {A B : Type*} [R₁ : RightBrace A] [R₂ : RightBrace B] :
    (equivLinearCycleSetHom (A := A) (B := B) :
      RightBraceHom A B → @LinearCycleSetHom A B R₁.toLinearCycleSet R₂.toLinearCycleSet) =
      RightBraceHom.toLinearCycleSetHom := rfl

@[simp, grind =] theorem equivLinearCycleSetHom_apply {A B : Type*} [R₁ : RightBrace A]
    [R₂ : RightBrace B] (f : RightBraceHom A B) :
    equivLinearCycleSetHom f = f.toLinearCycleSetHom := rfl

@[simp, grind =] theorem equivLinearCycleSetHom_symm_apply {A B : Type*} [R₁ : RightBrace A]
    [R₂ : RightBrace B] (g : @LinearCycleSetHom A B R₁.toLinearCycleSet R₂.toLinearCycleSet)
    (a : A) : equivLinearCycleSetHom.symm g a = g a := rfl

end RightBraceHom

namespace LinearCycleSetHom

/-- Reinterpret a `LinearCycleSetHom` between linear cycle sets as a `RightBraceHom` between
their associated right braces. -/
def toRightBraceHom {A B : Type*} [L₁ : LinearCycleSet A] [L₂ : LinearCycleSet B]
    (f : LinearCycleSetHom A B) :
    @RightBraceHom A B L₁.toRightBrace L₂.toRightBrace :=
  have hzero : f 0 = 0 := map_zero f
  have hadd : ∀ x y : A, f (x + y) = f x + f y := map_add f
  let _ : RightBrace A := L₁.toRightBrace
  let _ : RightBrace B := L₂.toRightBrace
  { toFun := f, map_zero' := hzero, map_add' := hadd, map_one' := hzero
    map_mul' := fun a b ↦ by
      change f ((L₁.sigma b).symm a + b) = (L₂.sigma (f b)).symm (f a) + f b
      rw [hadd, f.map_sigma_symm] }

theorem toRightBraceHom_def {A B : Type*} [L₁ : LinearCycleSet A] [L₂ : LinearCycleSet B]
    (f : LinearCycleSetHom A B) : (f.toRightBraceHom : A → B) = f := rfl

@[simp, grind =] theorem toRightBraceHom_apply {A B : Type*} [L₁ : LinearCycleSet A]
    [L₂ : LinearCycleSet B] (f : LinearCycleSetHom A B) (a : A) : f.toRightBraceHom a = f a := rfl

@[simp, grind =] theorem toRightBraceHom_id (A : Type*) [L : LinearCycleSet A] :
    (LinearCycleSetHom.id A).toRightBraceHom = @RightBraceHom.id A L.toRightBrace := rfl

@[simp, grind =] theorem toRightBraceHom_comp {A B C : Type*}
    [L₁ : LinearCycleSet A] [L₂ : LinearCycleSet B] [L₃ : LinearCycleSet C]
    (g : LinearCycleSetHom B C) (f : LinearCycleSetHom A B) :
    (g.comp f).toRightBraceHom =
      @RightBraceHom.comp A B C L₁.toRightBrace L₂.toRightBrace L₃.toRightBrace
        g.toRightBraceHom f.toRightBraceHom := rfl

/-- Canonical bijection between linear cycle set homomorphisms $A \to B$ and right brace
homomorphisms between the associated right braces. -/
def equivRightBraceHom {A B : Type*} [L₁ : LinearCycleSet A] [L₂ : LinearCycleSet B] :
    LinearCycleSetHom A B ≃ @RightBraceHom A B L₁.toRightBrace L₂.toRightBrace :=
  let _ : RightBrace A := L₁.toRightBrace
  let _ : RightBrace B := L₂.toRightBrace
  { toFun := LinearCycleSetHom.toRightBraceHom
    invFun := fun f ↦
      { toFun := f, map_zero' := f.map_zero', map_add' := f.map_add'
        map_sigma' := fun x y ↦ by
          have hmul : f (@LinearCycleSet.sigma A L₁ x y) * f x = f x + f y := by
            rw [← map_mul f, LinearCycleSet.toRightBrace_mul, Equiv.symm_apply_apply,
              add_comm y x, map_add f]
          have hmul' : @LinearCycleSet.sigma B L₂ (f x) (f y) * f x = f x + f y := by
            rw [LinearCycleSet.toRightBrace_mul, Equiv.symm_apply_apply, add_comm]
          exact mul_right_cancel (hmul.trans hmul'.symm) }
    left_inv := fun _ ↦ LinearCycleSetHom.ext fun _ ↦ rfl
    right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }

theorem equivRightBraceHom_def {A B : Type*} [L₁ : LinearCycleSet A] [L₂ : LinearCycleSet B] :
    (equivRightBraceHom (A := A) (B := B) :
      LinearCycleSetHom A B → @RightBraceHom A B L₁.toRightBrace L₂.toRightBrace) =
      LinearCycleSetHom.toRightBraceHom := rfl

@[simp, grind =] theorem equivRightBraceHom_apply {A B : Type*} [L₁ : LinearCycleSet A]
    [L₂ : LinearCycleSet B] (f : LinearCycleSetHom A B) :
    equivRightBraceHom f = f.toRightBraceHom := rfl

@[simp, grind =] theorem equivRightBraceHom_symm_apply {A B : Type*} [L₁ : LinearCycleSet A]
    [L₂ : LinearCycleSet B] (g : @RightBraceHom A B L₁.toRightBrace L₂.toRightBrace) (a : A) :
    equivRightBraceHom.symm g a = g a := rfl
end LinearCycleSetHom

namespace RightBraceEquiv
/-- Reinterpret a `RightBraceEquiv` as a `LinearCycleSetEquiv` between the associated linear
cycle sets. -/
def toLinearCycleSetEquiv {A B : Type*} [R₁ : RightBrace A] [R₂ : RightBrace B]
    (e : RightBraceEquiv A B) :
    @LinearCycleSetEquiv A B R₁.toLinearCycleSet R₂.toLinearCycleSet :=
  let _ : LinearCycleSet A := R₁.toLinearCycleSet
  let _ : LinearCycleSet B := R₂.toLinearCycleSet
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
    map_add' := e.map_add', map_sigma' := e.toRightBraceHom.toLinearCycleSetHom.map_sigma' }

theorem toLinearCycleSetEquiv_def {A B : Type*} [R₁ : RightBrace A] [R₂ : RightBrace B]
    (e : RightBraceEquiv A B) :
    @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _
      (@LinearCycleSetEquiv.instEquivLike A B R₁.toLinearCycleSet R₂.toLinearCycleSet))
      e.toLinearCycleSetEquiv = e := rfl

@[simp, grind =] theorem toLinearCycleSetEquiv_apply {A B : Type*} [R₁ : RightBrace A]
    [R₂ : RightBrace B] (e : RightBraceEquiv A B) (a : A) : e.toLinearCycleSetEquiv a = e a := rfl

@[simp, grind =] theorem toLinearCycleSetEquiv_symm_apply {A B : Type*} [R₁ : RightBrace A]
    [R₂ : RightBrace B] (e : RightBraceEquiv A B) (b : B) :
    @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _
      (@LinearCycleSetEquiv.instEquivLike B A R₂.toLinearCycleSet R₁.toLinearCycleSet))
      (@LinearCycleSetEquiv.symm A B R₁.toLinearCycleSet R₂.toLinearCycleSet
        e.toLinearCycleSetEquiv) b = e.symm b := rfl

/-- Canonical bijection between right brace isomorphisms $A \simeq B$ and linear cycle set
isomorphisms between the associated linear cycle sets. -/
def equivLinearCycleSetEquiv {A B : Type*} [R₁ : RightBrace A] [R₂ : RightBrace B] :
    RightBraceEquiv A B ≃ @LinearCycleSetEquiv A B R₁.toLinearCycleSet R₂.toLinearCycleSet :=
  let _ : LinearCycleSet A := R₁.toLinearCycleSet
  let _ : LinearCycleSet B := R₂.toLinearCycleSet
  { toFun := RightBraceEquiv.toLinearCycleSetEquiv
    invFun := fun e ↦
      { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
        map_add' := e.map_add'
        map_mul' := (RightBrace.map_mul_iff_map_sigma e.toAddEquiv.toAddMonoidHom).mpr
          fun x y ↦ e.map_sigma' x y }
    left_inv := fun _ ↦ RightBraceEquiv.ext fun _ ↦ rfl
    right_inv := fun _ ↦
      @LinearCycleSetEquiv.ext A B R₁.toLinearCycleSet R₂.toLinearCycleSet _ _ fun _ ↦ rfl }

@[simp, grind =] theorem equivLinearCycleSetEquiv_apply {A B : Type*} [R₁ : RightBrace A]
    [R₂ : RightBrace B] (e : RightBraceEquiv A B) :
    equivLinearCycleSetEquiv e = e.toLinearCycleSetEquiv := rfl

@[simp, grind =] theorem equivLinearCycleSetEquiv_symm_apply {A B : Type*} [R₁ : RightBrace A]
    [R₂ : RightBrace B] (e : @LinearCycleSetEquiv A B R₁.toLinearCycleSet R₂.toLinearCycleSet)
    (a : A) : equivLinearCycleSetEquiv.symm e a = e a := rfl
end RightBraceEquiv

namespace LinearCycleSetEquiv
/-- Reinterpret a `LinearCycleSetEquiv` as a `RightBraceEquiv` between the associated right
braces. -/
def toRightBraceEquiv {A B : Type*} [L₁ : LinearCycleSet A] [L₂ : LinearCycleSet B]
    (e : LinearCycleSetEquiv A B) :
    @RightBraceEquiv A B L₁.toRightBrace L₂.toRightBrace :=
  have hadd : ∀ x y : A, e (x + y) = e x + e y := map_add e
  let _ : RightBrace A := L₁.toRightBrace
  let _ : RightBrace B := L₂.toRightBrace
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
    map_add' := hadd
    map_mul' := fun a b ↦ by
      change e ((L₁.sigma b).symm a + b) = (L₂.sigma (e b)).symm (e a) + e b
      rw [hadd, e.map_sigma_symm] }

theorem toRightBraceEquiv_def {A B : Type*} [L₁ : LinearCycleSet A] [L₂ : LinearCycleSet B]
    (e : LinearCycleSetEquiv A B) :
    @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _
      (@RightBraceEquiv.instEquivLike A B L₁.toRightBrace L₂.toRightBrace))
      e.toRightBraceEquiv = e := rfl

@[simp, grind =] theorem toRightBraceEquiv_apply {A B : Type*} [L₁ : LinearCycleSet A]
    [L₂ : LinearCycleSet B] (e : LinearCycleSetEquiv A B) (a : A) : e.toRightBraceEquiv a = e a :=
  rfl

@[simp, grind =] theorem toRightBraceEquiv_symm_apply {A B : Type*} [L₁ : LinearCycleSet A]
    [L₂ : LinearCycleSet B] (e : LinearCycleSetEquiv A B) (b : B) :
    @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _
      (@RightBraceEquiv.instEquivLike B A L₂.toRightBrace L₁.toRightBrace))
      (@RightBraceEquiv.symm A B L₁.toRightBrace L₂.toRightBrace e.toRightBraceEquiv) b =
      e.symm b := rfl

/-- Canonical bijection between linear cycle set isomorphisms $A \simeq B$ and right brace
isomorphisms between the associated right braces. -/
def equivRightBraceEquiv {A B : Type*} [L₁ : LinearCycleSet A] [L₂ : LinearCycleSet B] :
    LinearCycleSetEquiv A B ≃ @RightBraceEquiv A B L₁.toRightBrace L₂.toRightBrace :=
  let _ : RightBrace A := L₁.toRightBrace
  let _ : RightBrace B := L₂.toRightBrace
  { toFun := LinearCycleSetEquiv.toRightBraceEquiv
    invFun := fun e ↦
      { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv
        map_add' := e.map_add'
        map_sigma' := (LinearCycleSetHom.equivRightBraceHom.symm e.toRightBraceHom).map_sigma' }
    left_inv := fun _ ↦ LinearCycleSetEquiv.ext fun _ ↦ rfl
    right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }

@[simp, grind =] theorem equivRightBraceEquiv_apply {A B : Type*} [L₁ : LinearCycleSet A]
    [L₂ : LinearCycleSet B] (e : LinearCycleSetEquiv A B) :
    equivRightBraceEquiv e = e.toRightBraceEquiv := rfl

@[simp, grind =] theorem equivRightBraceEquiv_symm_apply {A B : Type*} [L₁ : LinearCycleSet A]
    [L₂ : LinearCycleSet B] (e : @RightBraceEquiv A B L₁.toRightBrace L₂.toRightBrace) (a : A) :
    equivRightBraceEquiv.symm e a = e a := rfl
end LinearCycleSetEquiv

end RightBraceLinearCycleSetCorrespondence

section Witnesses
namespace LinearCycleSet

/-- Canonical trivial linear cycle set on `TrivialRightBrace` $G$ for any additive abelian group
$G$. -/
@[instance_reducible]
def trivialRightBrace (G : Type*) [AddCommGroup G] : LinearCycleSet (TrivialRightBrace G) :=
  RightBrace.toLinearCycleSet TrivialRightBrace.instRightBrace

/-- `TrivialRightBrace` $G$ induces a trivial linear cycle set for every additive abelian group
$G$. -/
theorem isTrivial_trivialRightBrace (G : Type*) [AddCommGroup G] :
    @IsTrivial (TrivialRightBrace G) (trivialRightBrace G) :=
  (RightBrace.isTrivial_toLinearCycleSet_iff TrivialRightBrace.instRightBrace).mpr
    TrivialRightBrace.isTrivial

/-- Positive trivial witness: `TrivialRightBrace ℤ` carries a nontrivial-carrier trivial linear
cycle set. -/
theorem exists_nontrivial_isTrivial :
    ∃ (A : Type) (inst : LinearCycleSet A), Nontrivial A ∧ @IsTrivial A inst :=
  ⟨TrivialRightBrace ℤ, trivialRightBrace ℤ, inferInstance, isTrivial_trivialRightBrace ℤ⟩

/-- Canonical finite non-trivial linear cycle set on `ZMod4LeftBraceᵐᵒᵖ` induced by the opposite
right brace of `ZMod4LeftBrace`. -/
@[instance_reducible]
def zmod4Opposite : LinearCycleSet ZMod4LeftBraceᵐᵒᵖ :=
  (LeftBrace.toRightBraceMulOpposite ZMod4LeftBrace.instLeftBrace).toLinearCycleSet

/-- `LinearCycleSet.zmod4Opposite` on `ZMod4LeftBraceᵐᵒᵖ` is not trivial. -/
theorem not_isTrivial_zmod4Opposite : ¬ @IsTrivial ZMod4LeftBraceᵐᵒᵖ zmod4Opposite := by
  rw [RightBrace.isTrivial_toLinearCycleSet_iff]; intro h
  have h1 := congr_arg (fun z : ZMod4LeftBraceᵐᵒᵖ ↦ z.unop.val)
    (h (MulOpposite.op (ZMod4LeftBrace.mk 1)) (MulOpposite.op (ZMod4LeftBrace.mk 1)))
  revert h1; decide

/-- Positive nontrivial finite witness: `ZMod4LeftBraceᵐᵒᵖ` carries a finite, nontrivial,
non-trivial-action linear cycle set. -/
theorem exists_nontrivial_finite_not_isTrivial :
    ∃ (A : Type) (inst : LinearCycleSet A), Finite A ∧ Nontrivial A ∧ ¬ @IsTrivial A inst :=
  ⟨ZMod4LeftBraceᵐᵒᵖ, zmod4Opposite, Finite.of_equiv ZMod4LeftBrace MulOpposite.opEquiv,
    inferInstance, not_isTrivial_zmod4Opposite⟩

section
open PaperLib.YangBaxter (AdjointBrace)
open PaperLib.NonUnitalRing (strictUpperE01 strictUpperE12 strictUpperTri3Rat
  strictUpperTri3Rat_noncommutative)
open scoped PaperLib.NonUnitalRing

/-- Canonical infinite non-commutative linear cycle set on
`PaperLib.YangBaxter.AdjointBrace PaperLib.NonUnitalRing.strictUpperTri3Rat` induced by
`TwoSidedBrace.toRightBrace`. -/
@[instance_reducible]
noncomputable def adjointStrictUpperTri3Rat :
    LinearCycleSet (AdjointBrace strictUpperTri3Rat) :=
  RightBrace.toLinearCycleSet TwoSidedBrace.toRightBrace

/-- `PaperLib.YangBaxter.AdjointBrace PaperLib.NonUnitalRing.strictUpperTri3Rat` is infinite. -/
theorem infinite_adjointStrictUpperTri3Rat :
    Infinite (AdjointBrace strictUpperTri3Rat) := by
  refine Infinite.of_injective (fun q : ℚ ↦ AdjointBrace.ofRing
      ⟨Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then q else 0, fun i j hij ↦ by
        simp only [Matrix.of_apply]; split_ifs with h
        · exfalso; obtain ⟨rfl, rfl⟩ := h; exact absurd hij (by decide)
        · rfl⟩) fun q₁ q₂ h ↦ ?_
  have h01 := congr_arg (fun M : AdjointBrace strictUpperTri3Rat ↦
    (M.toRing : Matrix (Fin 3) (Fin 3) ℚ) 0 1) h
  simp only [Matrix.of_apply, and_self, ↓reduceIte] at h01; exact h01

/-- Multiplication in the right brace `adjointStrictUpperTri3Rat.toRightBrace` is
non-commutative. -/
theorem adjointStrictUpperTri3Rat_noncommutative :
    @HMul.hMul _ _ _ (@instHMul _ adjointStrictUpperTri3Rat.toRightBrace.toMul)
      (AdjointBrace.ofRing strictUpperE01)
      (AdjointBrace.ofRing strictUpperE12) ≠
      @HMul.hMul _ _ _ (@instHMul _ adjointStrictUpperTri3Rat.toRightBrace.toMul)
        (AdjointBrace.ofRing strictUpperE12)
        (AdjointBrace.ofRing strictUpperE01) := by
  intro h; rw [adjointStrictUpperTri3Rat, RightBrace.toLinearCycleSet_toRightBrace] at h
  have hr := congr_arg AdjointBrace.toRing h
  rw [AdjointBrace.toRing_mul, AdjointBrace.toRing_mul] at hr
  have hr' : (strictUpperE01 + strictUpperE12) +
      strictUpperE01 * strictUpperE12 =
      (strictUpperE01 + strictUpperE12) +
        strictUpperE12 * strictUpperE01 := by
    simpa only [add_comm strictUpperE12 strictUpperE01] using hr
  exact strictUpperTri3Rat_noncommutative (add_left_cancel hr')

/-- `LinearCycleSet.adjointStrictUpperTri3Rat` is not a trivial linear cycle set. -/
theorem not_isTrivial_adjointStrictUpperTri3Rat :
    ¬ @IsTrivial (AdjointBrace strictUpperTri3Rat) adjointStrictUpperTri3Rat := by
  intro htriv
  have htr : @RightBrace.IsTrivial (AdjointBrace strictUpperTri3Rat)
      adjointStrictUpperTri3Rat.toRightBrace :=
    (isTrivial_toRightBrace_iff adjointStrictUpperTri3Rat).mpr htriv
  apply adjointStrictUpperTri3Rat_noncommutative
  have h1 := htr (AdjointBrace.ofRing strictUpperE01)
    (AdjointBrace.ofRing strictUpperE12)
  have h2 := htr (AdjointBrace.ofRing strictUpperE12)
    (AdjointBrace.ofRing strictUpperE01)
  exact (h1.trans (add_comm _ _)).trans h2.symm

/-- Positive infinite non-commutative witness:
`PaperLib.YangBaxter.AdjointBrace PaperLib.NonUnitalRing.strictUpperTri3Rat` carries an infinite
linear cycle set whose associated right brace multiplication is non-commutative. -/
theorem exists_infinite_noncommutative :
    ∃ (A : Type) (inst : LinearCycleSet A),
      Infinite A ∧ ¬ @IsTrivial A inst ∧
        ∃ a b : A,
          @HMul.hMul A A A (@instHMul A inst.toRightBrace.toMul) a b ≠
            @HMul.hMul A A A (@instHMul A inst.toRightBrace.toMul) b a :=
  ⟨AdjointBrace strictUpperTri3Rat, adjointStrictUpperTri3Rat,
    infinite_adjointStrictUpperTri3Rat, not_isTrivial_adjointStrictUpperTri3Rat,
    AdjointBrace.ofRing strictUpperE01,
    AdjointBrace.ofRing strictUpperE12, adjointStrictUpperTri3Rat_noncommutative⟩

end
/-- Negative witness: the degenerate cycle set `CycleSet.intSubPos` on $\mathbb{Z}$
does not extend to any `LinearCycleSet` structure (for any additive group law on $\mathbb{Z}$). -/
theorem not_exists_linearCycleSet_eq_intSubPos :
    ¬ ∃ inst : LinearCycleSet ℤ, @instCycleSet ℤ inst = CycleSet.intSubPos := by
  rintro ⟨inst, h⟩
  have hnd : @CycleSet.IsNondegenerate ℤ (@instCycleSet ℤ inst) := @instIsNondegenerate ℤ inst
  rw [h] at hnd; exact CycleSet.not_isNondegenerate_intSubPos hnd

/-- Negative axiom witness: `CycleSet.intSubPos` on $(\mathbb{Z}, +)$ fails the
additivity axiom `sigma_add`. -/
theorem intSubPos_not_sigma_add :
    ¬ ∀ x y z : ℤ,
      @CycleSet.sigma ℤ CycleSet.intSubPos x (y + z) =
        @CycleSet.sigma ℤ CycleSet.intSubPos x y +
          @CycleSet.sigma ℤ CycleSet.intSubPos x z := by
  intro h; have h1 := h 1 0 0
  simp only [CycleSet.intSubPos_sigma_apply, add_zero] at h1; omega

/-- Negative axiom witness: `CycleSet.intSubPos` on $(\mathbb{Z}, +)$ fails the
compatibility axiom `add_sigma`. -/
theorem intSubPos_not_add_sigma :
    ¬ ∀ x y z : ℤ,
      @CycleSet.sigma ℤ CycleSet.intSubPos (x + y) z =
        @CycleSet.sigma ℤ CycleSet.intSubPos
          (@CycleSet.sigma ℤ CycleSet.intSubPos x y)
          (@CycleSet.sigma ℤ CycleSet.intSubPos x z) := by
  intro h; have h1 := h 1 1 0
  simp only [CycleSet.intSubPos_sigma_apply] at h1; omega

end LinearCycleSet
end Witnesses

end YangBaxter
