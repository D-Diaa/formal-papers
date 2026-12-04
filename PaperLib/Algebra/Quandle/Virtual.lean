module

public import PaperLib.Algebra.Quandle.Basic
public import PaperLib.Algebra.Quandle.Subrack
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Permutation Racks, Virtual Racks, and Classical Rack Automorphism Groups

This module develops permutation (constant-action) racks, conjugation subquandles on unions of
conjugacy classes, virtual racks and their morphisms/isomorphisms (Manturov), and two classical
automorphism group characterizations: the Bardakov--Nasybullov--Singh criterion identifying
`Aut(Conj G)` with `MulAut G` precisely when `G` is centerless, and the
Elhamdadi--Macquarrie--Restrepo isomorphism identifying `Aut(Dihedral n)` with the affine group
`TauCeti.AffineGroup (ZMod n)`.

## Main declarations
- `Rack.Permutation`, `Rack.Permutation.instRack`, `Rack.Permutation.isQuandle_iff`,
  `Rack.Permutation.autMulEquivCentralizer`: permutation racks `(X, σ)` and their automorphism
  groups `C_{S_X}(σ)`.
- `Quandle.conjUnionSubrack`, `Quandle.isTrivial_conj_iff_comm`: conjugation subquandles on unions
  of conjugacy classes and triviality of `Quandle.Conj G` iff `G` is commutative.
- `Rack.Virtual`, `Rack.VirtualHom`, `Rack.VirtualEquiv`, `Rack.Virtual.inner`,
  `Quandle.conjLeftMul_isShelfHom_iff`, `Quandle.conjLeftMulVirtual`: virtual racks and virtual
  quandles, their homomorphisms and equivalences, inner virtual structures, and left-multiplication
  virtual structures on `Conj G`.
- `Quandle.mulAutToConjAut`, `Quandle.center_eq_bot_iff_conjAut_eq_mulAut`,
  `Quandle.conjAutEquivMulAut`: Bardakov--Nasybullov--Singh characterization of when every
  quandle automorphism of `Conj G` is a group automorphism.
- `Quandle.dihedralAffineEquiv`, `Quandle.dihedralAutEquivAffineGroup`:
  Elhamdadi--Macquarrie--Restrepo isomorphism `Aut(Dihedral n) ≃* TauCeti.AffineGroup (ZMod n)`.
-/

@[expose] public section

open scoped Quandles

/-! ### Permutation Racks -/

namespace Rack

/-- Type wrapper equipping a set `X` with the permutation (constant-action) rack structure
associated to a permutation `σ : Equiv.Perm X`, where `x ◃ y = σ y`. -/
@[ext] structure Permutation (X : Type*) (σ : Equiv.Perm X) where
  /-- Wraps an element of `X` into `Rack.Permutation X σ`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace Permutation

variable {X : Type*} {σ : Equiv.Perm X}

/-- Canonical bijection between `Rack.Permutation X σ` and `X`. -/
def equiv (X : Type*) (σ : Equiv.Perm X) : Permutation X σ ≃ X :=
  ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Rack.Permutation.equiv X σ`. -/
@[simp, grind =] theorem equiv_apply (x : Permutation X σ) : equiv X σ x = x.val := rfl

/-- Evaluation of `(Rack.Permutation.equiv X σ).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv X σ).symm x = ofVal x := rfl

/-- `Rack.Permutation X σ` is nonempty whenever `X` is nonempty. -/
instance instNonempty [h : Nonempty X] : Nonempty (Permutation X σ) := h.map ofVal

/-- `Rack.Permutation X σ` is inhabited whenever `X` is inhabited. -/
instance instInhabited [Inhabited X] : Inhabited (Permutation X σ) := ⟨ofVal default⟩

/-- `Rack.Permutation X σ` is a subsingleton whenever `X` is a subsingleton. -/
instance instSubsingleton [Subsingleton X] : Subsingleton (Permutation X σ) :=
  (equiv X σ).injective.subsingleton

/-- `Rack.Permutation X σ` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (Permutation X σ) :=
  (equiv X σ).symm.injective.nontrivial

/-- `Rack.Permutation X σ` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (Permutation X σ) :=
  Finite.of_equiv X (equiv X σ).symm

/-- `Rack.Permutation X σ` carries a canonical `Fintype` structure whenever `X` does. -/
instance instFintype [Fintype X] : Fintype (Permutation X σ) :=
  Fintype.ofEquiv X (equiv X σ).symm

/-- `Rack.Permutation X σ` has decidable equality whenever `X` does. -/
instance instDecidableEq [DecidableEq X] : DecidableEq (Permutation X σ) :=
  (equiv X σ).decidableEq

/-- Rack structure on `Rack.Permutation X σ` given by `x ◃ y = ofVal (σ y.val)` and
`x ◃⁻¹ y = ofVal (σ⁻¹ y.val)`. -/
instance instRack : Rack (Permutation X σ) where
  act _ y := ofVal (σ y.val)
  self_distrib := rfl
  invAct _ y := ofVal (σ⁻¹ y.val)
  left_inv _ y := by ext; exact σ.symm_apply_apply y.val
  right_inv _ y := by ext; exact σ.apply_symm_apply y.val

/-- Forward rack action on `Rack.Permutation X σ`. -/
@[simp, grind =] theorem act_eq (x y : Permutation X σ) : x ◃ y = ofVal (σ y.val) := rfl

/-- Inverse rack action on `Rack.Permutation X σ`. -/
@[simp, grind =] theorem invAct_eq (x y : Permutation X σ) : x ◃⁻¹ y = ofVal (σ⁻¹ y.val) := rfl

/-- The permutation rack `Rack.Permutation X σ` satisfies the quandle axiom `∀ x, x ◃ x = x`
if and only if `σ = 1`. -/
theorem isQuandle_iff : (∀ x : Permutation X σ, x ◃ x = x) ↔ σ = 1 := by
  constructor
  · intro h
    ext x
    have hx := congrArg val (h (ofVal x))
    simpa using hx
  · rintro rfl x
    ext
    simp

/-- Canonical shelf isomorphism identifying `Rack.Permutation X 1` with the trivial quandle
`Shelf.Trivial X`. -/
def oneEquivTrivial (X : Type*) : Permutation X 1 ≃◃ Shelf.Trivial X where
  toFun x := Shelf.Trivial.ofVal x.val
  invFun x := ofVal x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' := rfl

/-- Evaluation of `Rack.Permutation.oneEquivTrivial X`. -/
@[simp, grind =] theorem oneEquivTrivial_apply (x : Permutation X 1) :
    oneEquivTrivial X x = Shelf.Trivial.ofVal x.val := rfl

/-- Evaluation of `(Rack.Permutation.oneEquivTrivial X).symm`. -/
@[simp, grind =] theorem oneEquivTrivial_symm_apply (x : Shelf.Trivial X) :
    (oneEquivTrivial X).symm x = ofVal x.val := rfl

/-- A bijection `e : Equiv.Perm X` induces an automorphism of the permutation rack
`Rack.Permutation X σ` if and only if `e` centralizes `σ`. -/
theorem mem_centralizer_iff_map_act (e : Equiv.Perm X) :
    e ∈ Subgroup.centralizer ({σ} : Set (Equiv.Perm X)) ↔
      ∀ x y : Permutation X σ,
        (ofVal (e (x ◃ y).val) : Permutation X σ) =
          (ofVal (e x.val) : Permutation X σ) ◃ (ofVal (e y.val) : Permutation X σ) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h x y
    ext
    have hxy := Equiv.congr_fun h y.val
    simpa [Equiv.Perm.mul_apply] using hxy
  · intro h
    ext y
    have hxy := congrArg val (h (ofVal y) (ofVal y))
    simpa [Equiv.Perm.mul_apply] using hxy

/-- For any set `X` and `σ : Equiv.Perm X`, the automorphism group of the permutation
rack `Rack.Permutation X σ` is canonically isomorphic to the centralizer `C_{S_X}(σ)`. -/
def autMulEquivCentralizer (X : Type*) (σ : Equiv.Perm X) :
    (Permutation X σ ≃◃ Permutation X σ) ≃*
      Subgroup.centralizer ({σ} : Set (Equiv.Perm X)) where
  toFun f :=
    ⟨(equiv X σ).symm.trans (f.toEquiv.trans (equiv X σ)), by
      rw [Subgroup.mem_centralizer_singleton_iff]
      ext y
      have hf := congrArg val (f.map_act (ofVal y) (ofVal y))
      simpa [Equiv.Perm.mul_apply] using hf⟩
  invFun g :=
    { toEquiv := (equiv X σ).trans ((g : Equiv.Perm X).trans (equiv X σ).symm)
      map_act' := fun {x y} ↦ by
        ext
        have hg : (g : Equiv.Perm X) * σ = σ * (g : Equiv.Perm X) :=
          Subgroup.mem_centralizer_singleton_iff.mp g.2
        have hgy := Equiv.congr_fun hg y.val
        simpa [Equiv.Perm.mul_apply] using hgy }
  left_inv f := by ext x; rfl
  right_inv g := by apply Subtype.ext; ext x; rfl
  map_mul' f₁ f₂ := by apply Subtype.ext; ext x; rfl

/-- Evaluation of `Rack.Permutation.autMulEquivCentralizer` on an element of `X`. -/
@[simp, grind =] theorem autMulEquivCentralizer_apply_apply
    (f : Permutation X σ ≃◃ Permutation X σ) (x : X) :
    (autMulEquivCentralizer X σ f : Equiv.Perm X) x = (f (ofVal x)).val := rfl

/-- Evaluation of `(Rack.Permutation.autMulEquivCentralizer).symm` on an element of
`Rack.Permutation X σ`. -/
@[simp, grind =] theorem autMulEquivCentralizer_symm_apply_apply
    (g : Subgroup.centralizer ({σ} : Set (Equiv.Perm X))) (x : Permutation X σ) :
    (autMulEquivCentralizer X σ).symm g x = ofVal ((g : Equiv.Perm X) x.val) := rfl

/-- On any type `X`, the automorphism group of the trivial quandle `Shelf.Trivial X` is
canonically isomorphic to `Equiv.Perm X`. -/
def trivialAutMulEquivPerm (X : Type*) : (Shelf.Trivial X ≃◃ Shelf.Trivial X) ≃* Equiv.Perm X where
  toFun f := (Shelf.Trivial.equiv X).symm.trans (f.toEquiv.trans (Shelf.Trivial.equiv X))
  invFun e := Shelf.Trivial.mapEquiv e
  left_inv f := by ext x; rfl
  right_inv e := by ext x; rfl
  map_mul' f₁ f₂ := by ext x; rfl

/-- Evaluation of `Rack.Permutation.trivialAutMulEquivPerm`. -/
@[simp, grind =] theorem trivialAutMulEquivPerm_apply
    (f : Shelf.Trivial X ≃◃ Shelf.Trivial X) (x : X) :
    trivialAutMulEquivPerm X f x = (f (Shelf.Trivial.ofVal x)).val := rfl

/-- Evaluation of `(Rack.Permutation.trivialAutMulEquivPerm).symm`. -/
@[simp, grind =] theorem trivialAutMulEquivPerm_symm_apply
    (e : Equiv.Perm X) (x : Shelf.Trivial X) :
    (trivialAutMulEquivPerm X).symm e x = Shelf.Trivial.ofVal (e x.val) := rfl

end Permutation

end Rack

/-! ### Conjugation Subquandles on Unions of Conjugacy Classes -/

namespace Quandle

section ConjUnion

variable {G : Type*} [Group G]

/-- A union of conjugacy classes in a group `G` (a conjugation-invariant subset `X ⊆ G`) forms a
subquandle of the conjugation quandle `Quandle.Conj G`. -/
def conjUnionSubrack (X : Set G) (hX : ∀ g x : G, x ∈ X → g * x * g⁻¹ ∈ X) :
    Subquandle (Conj G) where
  carrier := X
  act_mem' := fun hx hy ↦ hX _ _ hy
  invAct_mem' := fun {x y} _ hy ↦ by
    have h := hX x⁻¹ y hy
    simpa [Quandle.conj_invAct_eq] using h

/-- Membership in `Quandle.conjUnionSubrack X hX`. -/
@[simp, grind =] theorem mem_conjUnionSubrack {X : Set G}
    {hX : ∀ g x : G, x ∈ X → g * x * g⁻¹ ∈ X} {x : Conj G} :
    x ∈ conjUnionSubrack X hX ↔ (x : G) ∈ X := Iff.rfl

/-- The conjugation quandle `Quandle.Conj G` is trivial if and only if `G` is commutative. -/
theorem isTrivial_conj_iff_comm :
    Shelf.IsTrivial (Conj G) ↔ ∀ x y : G, x * y = y * x := by
  constructor
  · intro h x y
    have hxy : (x : Conj G) ◃ (y : Conj G) = (y : Conj G) := h x y
    change x * y * x⁻¹ = y at hxy
    exact mul_inv_eq_iff_eq_mul.mp hxy
  · intro h x y
    change (x : G) * (y : G) * (x : G)⁻¹ = (y : G)
    rw [h x y, mul_inv_cancel_right]

end ConjUnion

end Quandle

/-! ### Virtual Racks, Homomorphisms, and Equivalences -/

namespace Rack

/-- A *virtual rack* (Manturov) is a rack `R` equipped with a distinguished rack automorphism
`aut : R ≃◃ R` (called its *virtual structure*). When `[Quandle R]`, this is a *virtual quandle*.
-/
@[ext] structure Virtual (R : Type*) [Rack R] where
  /-- The distinguished rack automorphism (virtual structure). -/
  aut : R ≃◃ R

/-- A homomorphism of virtual racks `(R₁, f₁) → (R₂, f₂)` is a rack homomorphism `R₁ →◃ R₂`
intertwining the distinguished virtual structures: `ψ (f₁ x) = f₂ (ψ x)`. -/
@[ext] structure VirtualHom {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (V₁ : Virtual R₁) (V₂ : Virtual R₂) extends R₁ →◃ R₂ where
  /-- Intertwining condition with the virtual structures. -/
  map_aut' : ∀ x : R₁, toFun (V₁.aut x) = V₂.aut (toFun x)

/-- Underlying rack homomorphism of a `Rack.VirtualHom`. -/
add_decl_doc VirtualHom.toShelfHom

/-- An isomorphism of virtual racks `(R₁, f₁) ≃ (R₂, f₂)` is a rack isomorphism `R₁ ≃◃ R₂`
intertwining the distinguished virtual structures: `ψ (f₁ x) = f₂ (ψ x)`. -/
structure VirtualEquiv {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]
    (V₁ : Virtual R₁) (V₂ : Virtual R₂) extends R₁ ≃◃ R₂ where
  /-- Intertwining condition with the virtual structures. -/
  map_aut' : ∀ x : R₁, toFun (V₁.aut x) = V₂.aut (toFun x)

/-- Underlying rack isomorphism of a `Rack.VirtualEquiv`. -/
add_decl_doc VirtualEquiv.toShelfEquiv

namespace VirtualHom

variable {R₁ R₂ R₃ : Type*} [Rack R₁] [Rack R₂] [Rack R₃]
variable {V₁ : Virtual R₁} {V₂ : Virtual R₂} {V₃ : Virtual R₃}

/-- `FunLike` instance for `Rack.VirtualHom`. -/
instance instFunLike : FunLike (VirtualHom V₁ V₂) R₁ R₂ where
  coe f := f.toFun
  coe_injective f₁ f₂ h := by
    cases f₁ with | mk s₁ _ =>
    cases f₂ with | mk s₂ _ =>
    congr 1
    exact DFunLike.coe_injective h

/-- Coercion of `f.toShelfHom` agrees with `f`. -/
@[simp] theorem coe_toShelfHom (f : VirtualHom V₁ V₂) : ⇑f.toShelfHom = f := rfl

/-- Evaluation of `f.toFun` agrees with `f`. -/
@[simp] theorem toFun_eq_coe (f : VirtualHom V₁ V₂) : f.toFun = f := rfl

/-- Every virtual rack homomorphism preserves the rack action `◃`. -/
@[simp, grind =] theorem map_act (f : VirtualHom V₁ V₂) (x y : R₁) :
    f (x ◃ y) = f x ◃ f y := f.toShelfHom.map_act

/-- Every virtual rack homomorphism preserves the inverse rack action `◃⁻¹`. -/
@[simp, grind =] theorem map_invAct (f : VirtualHom V₁ V₂) (x y : R₁) :
    f (x ◃⁻¹ y) = f x ◃⁻¹ f y := f.toShelfHom.map_invAct x y

/-- Every virtual rack homomorphism intertwines the virtual structures. -/
@[simp, grind =] theorem map_aut (f : VirtualHom V₁ V₂) (x : R₁) :
    f (V₁.aut x) = V₂.aut (f x) := f.map_aut' x

/-- Identity virtual rack homomorphism. -/
def id (V : Virtual R₁) : VirtualHom V V where
  toShelfHom := ShelfHom.id R₁
  map_aut' _ := rfl

/-- Evaluation of `Rack.VirtualHom.id`. -/
@[simp, grind =] theorem id_apply (V : Virtual R₁) (x : R₁) : id V x = x := rfl

/-- Composition of virtual rack homomorphisms. -/
def comp (g : VirtualHom V₂ V₃) (f : VirtualHom V₁ V₂) : VirtualHom V₁ V₃ where
  toShelfHom := g.toShelfHom.comp f.toShelfHom
  map_aut' x := by simp

/-- Evaluation of `Rack.VirtualHom.comp`. -/
@[simp, grind =] theorem comp_apply (g : VirtualHom V₂ V₃) (f : VirtualHom V₁ V₂) (x : R₁) :
    g.comp f x = g (f x) := rfl

end VirtualHom

namespace VirtualEquiv

variable {R₁ R₂ R₃ : Type*} [Rack R₁] [Rack R₂] [Rack R₃]
variable {V₁ : Virtual R₁} {V₂ : Virtual R₂} {V₃ : Virtual R₃}

/-- `EquivLike` instance for `Rack.VirtualEquiv`. -/
instance instEquivLike : EquivLike (VirtualEquiv V₁ V₂) R₁ R₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk s₁ _ =>
    cases e₂ with | mk s₂ _ =>
    congr 1
    exact DFunLike.coe_injective h₁

/-- Coercion of `e.toShelfEquiv` agrees with `e`. -/
@[simp] theorem coe_toShelfEquiv (e : VirtualEquiv V₁ V₂) : ⇑e.toShelfEquiv = e := rfl

/-- Evaluation of `e.toFun` agrees with `e`. -/
@[simp] theorem toFun_eq_coe (e : VirtualEquiv V₁ V₂) : e.toFun = e := rfl

/-- Two virtual rack equivalences are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : VirtualEquiv V₁ V₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Every virtual rack equivalence preserves the rack action `◃`. -/
@[simp, grind =] theorem map_act (e : VirtualEquiv V₁ V₂) (x y : R₁) :
    e (x ◃ y) = e x ◃ e y := e.toShelfEquiv.map_act x y

/-- Every virtual rack equivalence intertwines the virtual structures. -/
@[simp, grind =] theorem map_aut (e : VirtualEquiv V₁ V₂) (x : R₁) :
    e (V₁.aut x) = V₂.aut (e x) := e.map_aut' x

/-- Underlying virtual rack homomorphism of a `Rack.VirtualEquiv`. -/
def toVirtualHom (e : VirtualEquiv V₁ V₂) : VirtualHom V₁ V₂ where
  toShelfHom := e.toShelfEquiv.toShelfHom
  map_aut' := e.map_aut'

/-- Coercion of `e.toVirtualHom` agrees with `e`. -/
@[simp] theorem coe_toVirtualHom (e : VirtualEquiv V₁ V₂) : ⇑e.toVirtualHom = e := rfl

/-- Reflexive virtual rack equivalence. -/
@[refl] def refl (V : Virtual R₁) : VirtualEquiv V V where
  toShelfEquiv := ShelfEquiv.refl R₁
  map_aut' _ := rfl

/-- Evaluation of `Rack.VirtualEquiv.refl`. -/
@[simp, grind =] theorem refl_apply (V : Virtual R₁) (x : R₁) : refl V x = x := rfl

/-- Inverse of a virtual rack equivalence. -/
@[symm] def symm (e : VirtualEquiv V₁ V₂) : VirtualEquiv V₂ V₁ where
  toShelfEquiv := e.toShelfEquiv.symm
  map_aut' y := by
    apply e.toShelfEquiv.injective
    calc e.toShelfEquiv (e.toShelfEquiv.symm (V₂.aut y))
        = V₂.aut y := e.toShelfEquiv.apply_symm_apply (V₂.aut y)
      _ = V₂.aut (e.toShelfEquiv (e.toShelfEquiv.symm y)) := by
            rw [e.toShelfEquiv.apply_symm_apply y]
      _ = e.toShelfEquiv (V₁.aut (e.toShelfEquiv.symm y)) :=
            (e.map_aut (e.toShelfEquiv.symm y)).symm

/-- Evaluation of `e.symm` agrees with `e.toShelfEquiv.symm`. -/
@[simp, grind =] theorem symm_apply (e : VirtualEquiv V₁ V₂) (y : R₂) :
    e.symm y = e.toShelfEquiv.symm y := rfl

/-- Composition of virtual rack equivalences in diagram order. -/
@[trans] def trans (e₁ : VirtualEquiv V₁ V₂) (e₂ : VirtualEquiv V₂ V₃) :
    VirtualEquiv V₁ V₃ where
  toShelfEquiv := e₁.toShelfEquiv.trans e₂.toShelfEquiv
  map_aut' x := by
    change e₂ (e₁ (V₁.aut x)) = V₃.aut (e₂ (e₁ x))
    rw [e₁.map_aut, e₂.map_aut]

/-- Evaluation of `e₁.trans e₂`. -/
@[simp, grind =] theorem trans_apply (e₁ : VirtualEquiv V₁ V₂) (e₂ : VirtualEquiv V₂ V₃)
    (x : R₁) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Every bijective virtual rack homomorphism upgrades to a `Rack.VirtualEquiv`. -/
noncomputable def ofBijective (f : VirtualHom V₁ V₂) (hf : Function.Bijective f) :
    VirtualEquiv V₁ V₂ where
  toShelfEquiv := ShelfEquiv.ofBijective f.toShelfHom hf
  map_aut' := f.map_aut'

/-- Evaluation of `Rack.VirtualEquiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : VirtualHom V₁ V₂) (hf : Function.Bijective f)
    (x : R₁) : ofBijective f hf x = f x := rfl

end VirtualEquiv

namespace Virtual

/-- For any rack `R` and any element `x : R`, the inner automorphism `Rack.innerAut x` defines
a virtual structure `(R, s_x)` on `R`. -/
def inner {R : Type*} [Rack R] (x : R) : Virtual R :=
  ⟨Rack.innerAut x⟩

/-- The distinguished automorphism of `Rack.Virtual.inner x` is `Rack.innerAut x`. -/
@[simp, grind =] theorem inner_aut {R : Type*} [Rack R] (x : R) :
    (inner x).aut = Rack.innerAut x := rfl

/-- Evaluation of the virtual structure `(Rack.Virtual.inner x).aut` is `x ◃ y`. -/
@[simp, grind =] theorem inner_aut_apply {R : Type*} [Rack R] (x y : R) :
    (inner x).aut y = x ◃ y := rfl

end Virtual

end Rack

/-! ### Left-Multiplication Virtual Structures and Centerless Conjugation Quandles -/

namespace Quandle

section ConjVirtual

variable {G : Type*} [Group G]

/-- Left multiplication by `g : G` is a quandle endomorphism of `Quandle.Conj G` if and only if
`g` belongs to the center `Subgroup.center G`. -/
theorem conjLeftMul_isShelfHom_iff (g : G) :
    (∀ x y : Conj G, (g * (x ◃ y : G) : G) = ((g * (x : G) : Conj G) ◃ (g * (y : G) : Conj G))) ↔
      g ∈ Subgroup.center G := by
  constructor
  · intro h
    rw [Subgroup.mem_center_iff]
    intro y
    have hy := h (1 : G) y
    simp only [conj_act_eq_conj, one_mul, inv_one, mul_one] at hy
    have hmul : g * (y * g) = g * (g * y) := by
      calc g * (y * g) = (g * y) * g := by group
        _ = (g * (g * y) * g⁻¹) * g := by rw [← hy]
        _ = g * (g * y) := by group
    exact mul_left_cancel hmul
  · intro hg x y
    simp only [conj_act_eq_conj]
    have hcomm : ∀ z : G, z * g = g * z := Subgroup.mem_center_iff.mp hg
    have hcomm_inv : x⁻¹ * g⁻¹ = g⁻¹ * x⁻¹ := by
      have hx := hcomm x
      calc x⁻¹ * g⁻¹ = (g * x)⁻¹ := by group
        _ = (x * g)⁻¹ := by rw [hx]
        _ = g⁻¹ * x⁻¹ := by group
    calc g * (x * y * x⁻¹) = g * x * y * (g * g⁻¹ * x⁻¹) := by group
      _ = g * x * (y * g) * (g⁻¹ * x⁻¹) := by group
      _ = g * x * (g * y) * (x⁻¹ * g⁻¹) := by rw [hcomm y, ← hcomm_inv]
      _ = g * x * (g * y) * (g * x)⁻¹ := by group

/-- For `g ∈ Subgroup.center G`, left multiplication `h ↦ g * h` defines a virtual structure on
the conjugation quandle `Quandle.Conj G`. -/
def conjLeftMulAut (g : G) (hg : g ∈ Subgroup.center G) : Conj G ≃◃ Conj G where
  toEquiv := Equiv.mulLeft g
  map_act' := fun {x y} ↦ (conjLeftMul_isShelfHom_iff g).mpr hg x y

/-- Evaluation of `Quandle.conjLeftMulAut`. -/
@[simp, grind =] theorem conjLeftMulAut_apply (g : G) (hg : g ∈ Subgroup.center G) (x : Conj G) :
    conjLeftMulAut g hg x = (g * (x : G) : G) := rfl

/-- The virtual quandle `(Conj G, m_g)` associated to a central element `g ∈ Z(G)`. -/
def conjLeftMulVirtual (g : G) (hg : g ∈ Subgroup.center G) : Rack.Virtual (Conj G) :=
  ⟨conjLeftMulAut g hg⟩

/-- The distinguished automorphism of `Quandle.conjLeftMulVirtual` is `conjLeftMulAut`. -/
@[simp, grind =] theorem conjLeftMulVirtual_aut (g : G) (hg : g ∈ Subgroup.center G) :
    (conjLeftMulVirtual g hg).aut = conjLeftMulAut g hg := rfl

variable (G) in
/-- Canonical injective group homomorphism embedding `MulAut G` into the quandle automorphism
group `Conj G ≃◃ Conj G`. -/
def mulAutToConjAut : MulAut G →* (Conj G ≃◃ Conj G) where
  toFun φ :=
    { toEquiv := φ.toEquiv
      map_act' := fun {x y} ↦ by
        change φ ((x : G) * (y : G) * (x : G)⁻¹) = φ x * φ y * (φ x)⁻¹
        simp }
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

/-- Evaluation of `Quandle.mulAutToConjAut`. -/
@[simp, grind =] theorem mulAutToConjAut_apply (φ : MulAut G) (x : Conj G) :
    mulAutToConjAut G φ x = φ x := rfl

/-- `Quandle.mulAutToConjAut G` is injective. -/
theorem mulAutToConjAut_injective : Function.Injective (mulAutToConjAut G) := by
  intro φ₁ φ₂ h
  ext x
  exact DFunLike.congr_fun h x

/-- **Bardakov--Nasybullov--Singh criterion**: for any group `G`, the center `Subgroup.center G`
is trivial if and only if every quandle automorphism of `Quandle.Conj G` is a group automorphism
of `G` (i.e., `Quandle.mulAutToConjAut G` is surjective). -/
theorem center_eq_bot_iff_conjAut_eq_mulAut :
    Subgroup.center G = ⊥ ↔ Function.Surjective (mulAutToConjAut G) := by
  constructor
  · intro hZ f
    have hmul : ∀ x y : G, (f (x * y : G) : G) = (f x : G) * (f y : G) := by
      intro x y
      have hmem : ((f x : G) * (f y : G))⁻¹ * (f (x * y : G) : G) ∈ Subgroup.center G := by
        rw [Subgroup.mem_center_iff]
        intro w
        obtain ⟨z, rfl⟩ := f.surjective w
        have h1 : (f (x * y : G) : G) * (f z : G) * (f (x * y : G) : G)⁻¹ =
            (f ((x * y) * z * (x * y)⁻¹ : G) : G) :=
          (f.map_act (x * y : G) z).symm
        have h2a : f (x ◃ (y ◃ z)) = f x ◃ f (y ◃ z) := f.map_act x (y ◃ z)
        have h2b : f (y ◃ z) = f y ◃ f z := f.map_act y z
        rw [h2b] at h2a
        have h2 : (f (x * (y * z * y⁻¹) * x⁻¹ : G) : G) =
            (f x : G) * ((f y : G) * (f z : G) * (f y : G)⁻¹) * (f x : G)⁻¹ := by
          simpa [conj_act_eq_conj] using h2a
        have h3 : ((x * y) * z * (x * y)⁻¹ : G) = x * (y * z * y⁻¹) * x⁻¹ := by group
        have hconj : (f (x * y : G) : G) * (f z : G) * (f (x * y : G) : G)⁻¹ =
            ((f x : G) * (f y : G)) * (f z : G) * ((f x : G) * (f y : G))⁻¹ := by
          rw [h1, h3, h2]; group
        have hmul_eq : (f (x * y : G) : G) * (f z : G) =
            ((f x : G) * (f y : G)) * (f z : G) * ((f x : G) * (f y : G))⁻¹ *
              (f (x * y : G) : G) := by
          rw [← hconj]; group
        calc (f z : G) * (((f x : G) * (f y : G))⁻¹ * (f (x * y : G) : G))
            = ((f x : G) * (f y : G))⁻¹ *
                (((f x : G) * (f y : G)) * (f z : G) * ((f x : G) * (f y : G))⁻¹ *
                  (f (x * y : G) : G)) := by group
          _ = ((f x : G) * (f y : G))⁻¹ * ((f (x * y : G) : G) * (f z : G)) := by rw [← hmul_eq]
          _ = (((f x : G) * (f y : G))⁻¹ * (f (x * y : G) : G)) * (f z : G) := by group
      rw [hZ, Subgroup.mem_bot] at hmem
      exact (inv_mul_eq_one.mp hmem).symm
    refine ⟨{ toEquiv := f.toEquiv, map_mul' := hmul }, ?_⟩
    ext x
    rfl
  · intro hsurj
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    obtain ⟨φ, hφ⟩ := hsurj (conjLeftMulAut g hg)
    have h1 := DFunLike.congr_fun hφ (1 : G)
    change φ 1 = g * 1 at h1
    simpa [map_one, mul_one] using h1.symm

/-- Equivalence form of `Quandle.center_eq_bot_iff_conjAut_eq_mulAut` stated via the range of
`Quandle.mulAutToConjAut G`. -/
theorem center_eq_bot_iff_range_mulAutToConjAut_eq_top :
    Subgroup.center G = ⊥ ↔ (mulAutToConjAut G).range = ⊤ := by
  rw [center_eq_bot_iff_conjAut_eq_mulAut, MonoidHom.range_eq_top]

/-- For a centerless group `G`, `Quandle.conjAutEquivMulAut` is the canonical group isomorphism
`(Conj G ≃◃ Conj G) ≃* MulAut G`. -/
noncomputable def conjAutEquivMulAut (hZ : Subgroup.center G = ⊥) :
    (Conj G ≃◃ Conj G) ≃* MulAut G :=
  (MulEquiv.ofBijective (mulAutToConjAut G)
    ⟨mulAutToConjAut_injective, center_eq_bot_iff_conjAut_eq_mulAut.mp hZ⟩).symm

/-- Evaluation of `(Quandle.conjAutEquivMulAut hZ).symm`. -/
@[simp, grind =] theorem conjAutEquivMulAut_symm_apply (hZ : Subgroup.center G = ⊥)
    (φ : MulAut G) (x : Conj G) :
    (conjAutEquivMulAut hZ).symm φ x = φ x := rfl

/-- Evaluation of `Quandle.conjAutEquivMulAut hZ`. -/
@[simp, grind =] theorem conjAutEquivMulAut_apply (hZ : Subgroup.center G = ⊥)
    (f : Conj G ≃◃ Conj G) (x : G) :
    conjAutEquivMulAut hZ f x = (f x : G) := by
  have h := (conjAutEquivMulAut hZ).symm_apply_apply f
  have hx := DFunLike.congr_fun h x
  exact hx

end ConjVirtual

/-! ### Automorphism Group of the Dihedral Quandle -/

section DihedralAut

/-- The affine transformation `x ↦ a + u * x` on `Quandle.Dihedral n` associated to an element
`g = (a, u) ∈ TauCeti.AffineGroup (ZMod n)`, bundled as a quandle automorphism of `Dihedral n`. -/
def dihedralAffineEquiv (n : ℕ) (g : TauCeti.AffineGroup (ZMod n)) :
    Dihedral n ≃◃ Dihedral n where
  toFun x := Dihedral.ofZMod (g.left.toAdd + (g.right : ZMod n) * Dihedral.toZMod x)
  invFun y := Dihedral.ofZMod ((g.right⁻¹ : (ZMod n)ˣ) * (Dihedral.toZMod y - g.left.toAdd))
  left_inv x := by
    ext
    simp only [Dihedral.toZMod_ofZMod]
    calc ((g.right⁻¹ : (ZMod n)ˣ) : ZMod n) *
            (g.left.toAdd + (g.right : ZMod n) * Dihedral.toZMod x - g.left.toAdd)
        = ((g.right⁻¹ : (ZMod n)ˣ) : ZMod n) * (g.right : ZMod n) * Dihedral.toZMod x := by ring
      _ = Dihedral.toZMod x := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv y := by
    ext
    simp only [Dihedral.toZMod_ofZMod]
    calc g.left.toAdd + (g.right : ZMod n) *
            (((g.right⁻¹ : (ZMod n)ˣ) : ZMod n) * (Dihedral.toZMod y - g.left.toAdd))
        = g.left.toAdd + ((g.right : ZMod n) * ((g.right⁻¹ : (ZMod n)ˣ) : ZMod n)) *
            (Dihedral.toZMod y - g.left.toAdd) := by ring
      _ = Dihedral.toZMod y := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]; ring
  map_act' := fun {x y} ↦ by
    ext
    simp only [Dihedral.toZMod_act, Dihedral.toZMod_ofZMod]
    ring

/-- Evaluation of `Quandle.dihedralAffineEquiv n g` in `ZMod n` coordinates. -/
@[simp, grind =] theorem toZMod_dihedralAffineEquiv (n : ℕ) (g : TauCeti.AffineGroup (ZMod n))
    (x : Dihedral n) :
    Dihedral.toZMod (dihedralAffineEquiv n g x) =
      g.left.toAdd + (g.right : ZMod n) * Dihedral.toZMod x := rfl

private theorem dihedral_aut_nat_formula {n : ℕ} (f : Dihedral n ≃◃ Dihedral n) :
    ∀ k : ℕ, Dihedral.toZMod (f (Dihedral.ofZMod (k : ZMod n))) =
      Dihedral.toZMod (f (Dihedral.ofZMod 0)) +
        (Dihedral.toZMod (f (Dihedral.ofZMod 1)) - Dihedral.toZMod (f (Dihedral.ofZMod 0))) *
          (k : ZMod n) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      have hact : Dihedral.ofZMod ((m + 2 : ℕ) : ZMod n) =
          Dihedral.ofZMod ((m + 1 : ℕ) : ZMod n) ◃ Dihedral.ofZMod (m : ZMod n) := by
        ext
        simp only [Dihedral.toZMod_ofZMod, Dihedral.toZMod_act]
        push_cast
        ring
      rw [hact, f.map_act, Dihedral.toZMod_act,
        ih (m + 1) (by omega), ih m (by omega)]
      push_cast
      ring

private theorem dihedral_aut_int_formula {n : ℕ} (f : Dihedral n ≃◃ Dihedral n) (z : ℤ) :
    Dihedral.toZMod (f (Dihedral.ofZMod (z : ZMod n))) =
      Dihedral.toZMod (f (Dihedral.ofZMod 0)) +
        (Dihedral.toZMod (f (Dihedral.ofZMod 1)) - Dihedral.toZMod (f (Dihedral.ofZMod 0))) *
          (z : ZMod n) := by
  rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
  · simpa using dihedral_aut_nat_formula f k
  · have hact : Dihedral.ofZMod ((-(k : ℤ) : ℤ) : ZMod n) =
        Dihedral.ofZMod (0 : ZMod n) ◃ Dihedral.ofZMod (k : ZMod n) := by
      ext
      simp only [Dihedral.toZMod_ofZMod, Dihedral.toZMod_act]
      push_cast
      ring
    rw [hact, f.map_act, Dihedral.toZMod_act, dihedral_aut_nat_formula f k]
    push_cast
    ring

private theorem dihedral_aut_formula {n : ℕ} (f : Dihedral n ≃◃ Dihedral n) (x : Dihedral n) :
    Dihedral.toZMod (f x) =
      Dihedral.toZMod (f (Dihedral.ofZMod 0)) +
        (Dihedral.toZMod (f (Dihedral.ofZMod 1)) - Dihedral.toZMod (f (Dihedral.ofZMod 0))) *
          Dihedral.toZMod x := by
  cases n with
  | zero =>
    have h := dihedral_aut_int_formula f (Dihedral.toZMod x)
    have hz : (Int.cast (R := ZMod 0) (Dihedral.toZMod x)) = Dihedral.toZMod x := Int.cast_id
    rw [hz, Dihedral.ofZMod_toZMod] at h
    exact h
  | succ m =>
    have hx : x = Dihedral.ofZMod (((Dihedral.toZMod x).val : ℕ) : ZMod (m + 1)) := by
      ext; simp
    rw [hx]
    simpa using dihedral_aut_nat_formula f (Dihedral.toZMod x).val

private theorem dihedral_aut_isUnit_slope {n : ℕ} (f : Dihedral n ≃◃ Dihedral n) :
    IsUnit (Dihedral.toZMod (f (Dihedral.ofZMod 1)) - Dihedral.toZMod (f (Dihedral.ofZMod 0))) := by
  obtain ⟨y, hy⟩ := f.surjective (Dihedral.ofZMod (Dihedral.toZMod (f (Dihedral.ofZMod 0)) + 1))
  have hval := congrArg Dihedral.toZMod hy
  rw [dihedral_aut_formula f y, Dihedral.toZMod_ofZMod] at hval
  have hmul : (Dihedral.toZMod (f (Dihedral.ofZMod 1)) - Dihedral.toZMod (f (Dihedral.ofZMod 0))) *
      Dihedral.toZMod y = 1 := by
    have := congrArg (fun t ↦ t - Dihedral.toZMod (f (Dihedral.ofZMod 0))) hval
    simpa using this
  exact isUnit_iff_exists_inv.mpr ⟨Dihedral.toZMod y, hmul⟩

/-- Canonical group homomorphism `TauCeti.AffineGroup (ZMod n) →* (Dihedral n ≃◃ Dihedral n)`
sending `(a, u)` to the affine automorphism `x ↦ a + u * x`. -/
def affineGroupToDihedralAut (n : ℕ) :
    TauCeti.AffineGroup (ZMod n) →* (Dihedral n ≃◃ Dihedral n) where
  toFun := dihedralAffineEquiv n
  map_one' := by ext x; simp
  map_mul' g₁ g₂ := by
    ext x
    simp only [ShelfEquiv.mul_apply, toZMod_dihedralAffineEquiv,
      SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      toAdd_mul, TauCeti.affineAction_apply_toAdd, Units.val_mul]
    ring

/-- Evaluation of `Quandle.affineGroupToDihedralAut n`. -/
@[simp, grind =] theorem affineGroupToDihedralAut_apply (n : ℕ)
    (g : TauCeti.AffineGroup (ZMod n)) :
    affineGroupToDihedralAut n g = dihedralAffineEquiv n g := rfl

/-- **Elhamdadi--Macquarrie--Restrepo theorem**: for every `n : ℕ`, the automorphism group of
the dihedral quandle `Quandle.Dihedral n` is canonically isomorphic to the affine group
`TauCeti.AffineGroup (ZMod n)` (the holomorph of `ZMod n`), via `g = (a, u) ↦ (x ↦ a + u * x)`.
-/
noncomputable def dihedralAutEquivAffineGroup (n : ℕ) :
    (Dihedral n ≃◃ Dihedral n) ≃* TauCeti.AffineGroup (ZMod n) :=
  (MulEquiv.ofBijective (affineGroupToDihedralAut n)
    ⟨by
      intro g₁ g₂ h
      have h0 := congrArg Dihedral.toZMod (DFunLike.congr_fun h (Dihedral.ofZMod 0))
      have h1 := congrArg Dihedral.toZMod (DFunLike.congr_fun h (Dihedral.ofZMod 1))
      simp only [affineGroupToDihedralAut_apply, toZMod_dihedralAffineEquiv,
        Dihedral.toZMod_ofZMod, mul_zero, add_zero, mul_one] at h0 h1
      ext
      · exact h0
      · have hsub := congrArg (fun t ↦ t - g₁.left.toAdd) h1
        rw [h0] at hsub
        simpa using hsub,
     by
      intro f
      let a : ZMod n := Dihedral.toZMod (f (Dihedral.ofZMod 0))
      let u : (ZMod n)ˣ := (dihedral_aut_isUnit_slope f).unit
      refine ⟨⟨Multiplicative.ofAdd a, u⟩, ?_⟩
      ext x
      simp only [affineGroupToDihedralAut_apply, toZMod_dihedralAffineEquiv, toAdd_ofAdd,
        u, IsUnit.unit_spec, a]
      exact (dihedral_aut_formula f x).symm⟩).symm

/-- Evaluation of `(Quandle.dihedralAutEquivAffineGroup n).symm` gives `dihedralAffineEquiv n`. -/
@[simp, grind =] theorem dihedralAutEquivAffineGroup_symm_apply (n : ℕ)
    (g : TauCeti.AffineGroup (ZMod n)) :
    (dihedralAutEquivAffineGroup n).symm g = dihedralAffineEquiv n g := rfl

/-- Coordinate formula for `Quandle.dihedralAutEquivAffineGroup n f` evaluated on `x`. -/
@[simp, grind =] theorem dihedralAutEquivAffineGroup_left_toAdd (n : ℕ)
    (f : Dihedral n ≃◃ Dihedral n) :
    (dihedralAutEquivAffineGroup n f).left.toAdd = Dihedral.toZMod (f (Dihedral.ofZMod 0)) := by
  have h := (dihedralAutEquivAffineGroup n).symm_apply_apply f
  have h0 := congrArg Dihedral.toZMod (DFunLike.congr_fun h (Dihedral.ofZMod 0))
  simp only [dihedralAutEquivAffineGroup_symm_apply, toZMod_dihedralAffineEquiv,
    Dihedral.toZMod_ofZMod, mul_zero, add_zero] at h0
  exact h0

/-- Linear-part formula for `Quandle.dihedralAutEquivAffineGroup n f`. -/
@[simp, grind =] theorem dihedralAutEquivAffineGroup_right_val (n : ℕ)
    (f : Dihedral n ≃◃ Dihedral n) :
    ((dihedralAutEquivAffineGroup n f).right : ZMod n) =
      Dihedral.toZMod (f (Dihedral.ofZMod 1)) - Dihedral.toZMod (f (Dihedral.ofZMod 0)) := by
  have h := (dihedralAutEquivAffineGroup n).symm_apply_apply f
  have h1 := congrArg Dihedral.toZMod (DFunLike.congr_fun h (Dihedral.ofZMod 1))
  simp only [dihedralAutEquivAffineGroup_symm_apply, toZMod_dihedralAffineEquiv,
    Dihedral.toZMod_ofZMod, mul_one, dihedralAutEquivAffineGroup_left_toAdd] at h1
  exact eq_sub_of_add_eq' h1

end DihedralAut

end Quandle
