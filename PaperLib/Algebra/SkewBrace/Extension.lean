module

public import PaperLib.Algebra.RotaBaxterGroup.GroupClass
public import PaperLib.Algebra.SkewBrace.Basic
public import PaperLib.GroupTheory.Automorphism.AbsoluteCenter
public import PaperLib.GroupTheory.Automorphism.Outer
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupExtension.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group

/-!
# Skew Left Brace Extensions, Descendant Groups, and Complete Group Rigidity

This module connects `RotaBaxterGroup.GroupClass`, `SkewLeftBrace`, `AddGroupExtension`, and
`Group.IsComplete` following Guarnieri–Vendramin (2017) and Bardakov–Gubarev (2022):

- **Descendant group of a Rota–Baxter group** (`RotaBaxterGroup.descendantMul`,
  `RotaBaxterGroup.descendantInv`, `RotaBaxterGroup.Descendant`): the group $(G, \circ_{R_G})$ with
  multiplication $x \circ_{R_G} y = x R_G(x) y R_G(x)^{-1}$, the homomorphism
  `RotaBaxterGroup.rbOpDescendantHom : Descendant G →* G`, functoriality on morphisms,
  isomorphisms, and quotients, and abelian triviality.
- **Skew left brace extensions** (`SkewLeftBrace.Extension`, `SkewLeftBrace.Extension.Equiv`):
  short exact sequences `0 → I → E → H → 0` of `SkewLeftBrace`s over `AddGroupExtension I E H`
  whose inclusion and projection preserve circle multiplication `*`.
- **Bardakov–Gubarev skew left brace functor** (`RotaBaxterGroup.Brace`,
  `RotaBaxterGroup.Hom.toSkewLeftBraceHom`, `RotaBaxterGroup.Equiv.toSkewLeftBraceEquiv`,
  `RotaBaxterGroup.Brace.exists_skewLeftBraceEquiv_not_commute_rbOp`): equips `Additive G` with the
  canonical `SkewLeftBrace` structure induced by `descendantMul`, together with the
  $\mathbb{Z}/3\mathbb{Z}$ non-fullness witness.
- **Additive complete groups and Bardakov–Gubarev uniqueness** (`AddGroup.IsComplete`,
  `Group.rbOp_eq_of_descendantMul_eq`, `Group.not_isComplete_zmod_two`,
  `Group.not_isComplete_perm_fin_three_prod`,
  `SkewLeftBrace.existsUnique_isRotaBaxterOp_of_isComplete`): every skew left brace whose additive
  group is complete arises from a unique weight-$1$ Rota–Baxter operator.

## Main declarations

- `RotaBaxterGroup.descendantMul`, `RotaBaxterGroup.descendantInv`, `RotaBaxterGroup.Descendant`,
  `RotaBaxterGroup.rbOpDescendantHom`, `RotaBaxterGroup.Hom.toDescendantHom`,
  `RotaBaxterGroup.Equiv.toDescendantMulEquiv`, `QuotientGroup.mk_descendantMul`.
- `SkewLeftBrace.Extension`, `SkewLeftBrace.Extension.inlBraceHom`,
  `SkewLeftBrace.Extension.rightBraceHom`, `SkewLeftBrace.Extension.Equiv`.
- `RotaBaxterGroup.Brace`, `RotaBaxterGroup.Brace.mulEquivDescendant`,
  `RotaBaxterGroup.Hom.toSkewLeftBraceHom`, `RotaBaxterGroup.Equiv.toSkewLeftBraceEquiv`,
  `RotaBaxterGroup.Brace.exists_skewLeftBraceEquiv_not_commute_rbOp`.
- `AddGroup.IsComplete`, `AddGroup.isComplete_iff`, `Group.rbOp_eq_of_descendantMul_eq`,
  `Group.not_isComplete_zmod_two`, `Group.not_isComplete_perm_fin_three_prod`,
  `SkewLeftBrace.existsUnique_isRotaBaxterOp_of_isComplete`.
-/

public section

open PaperLib (SkewLeftBraceHom SkewLeftBraceEquiv)

/-! ### 1. Bardakov–Gubarev Descendant Group of a Rota–Baxter Group -/

namespace RotaBaxterGroup

section DescendantOp
variable {G : Type*} [GroupClass G]

/-- The Bardakov–Gubarev descendant multiplication `x ∘ y = x * rbOp x * y * (rbOp x)⁻¹` on `G`. -/
@[expose] def descendantMul (x y : G) : G := x * rbOp x * y * (rbOp x)⁻¹

lemma descendantMul_def (x y : G) : descendantMul x y = x * rbOp x * y * (rbOp x)⁻¹ := rfl

/-- The Bardakov–Gubarev descendant inverse `(rbOp x)⁻¹ * x⁻¹ * rbOp x` on `G`. -/
@[expose] def descendantInv (x : G) : G := (rbOp x)⁻¹ * x⁻¹ * rbOp x

lemma descendantInv_def (x : G) : descendantInv x = (rbOp x)⁻¹ * x⁻¹ * rbOp x := rfl

/-- `RotaBaxterGroup.rbOp` is multiplicative with respect to `descendantMul`. -/
@[simp, grind =] theorem rbOp_descendantMul (x y : G) :
    rbOp (descendantMul x y) = rbOp x * rbOp y :=
  (rbOp_mul_rbOp x y).symm

/-- `RotaBaxterGroup.rbOp` sends `descendantInv x` to `(rbOp x)⁻¹`. -/
@[simp, grind =] theorem rbOp_descendantInv (x : G) :
    rbOp (descendantInv x) = (rbOp x)⁻¹ :=
  rbOp_inv_conj x

/-- Associativity of `descendantMul`. -/
theorem descendantMul_assoc (x y z : G) :
    descendantMul (descendantMul x y) z = descendantMul x (descendantMul y z) := by
  simp only [descendantMul_def]; rw [← rbOp_mul_rbOp x y]; group

/-- Left identity law `1 ∘ x = x` for `descendantMul`. -/
@[simp, grind =] theorem one_descendantMul (x : G) : descendantMul (1 : G) x = x := by
  simp [descendantMul_def]

/-- Right identity law `x ∘ 1 = x` for `descendantMul`. -/
@[simp, grind =] theorem descendantMul_one (x : G) : descendantMul x (1 : G) = x := by
  simp [descendantMul_def, mul_assoc]

/-- Left inverse law `descendantInv x ∘ x = 1` for `descendantMul`. -/
@[simp] theorem descendantInv_descendantMul (x : G) : descendantMul (descendantInv x) x = 1 := by
  rw [descendantMul_def, rbOp_descendantInv, descendantInv_def]; group

/-- Right inverse law `x ∘ descendantInv x = 1` for `descendantMul`. -/
@[simp] theorem descendantMul_descendantInv (x : G) : descendantMul x (descendantInv x) = 1 := by
  simp only [descendantMul_def, descendantInv_def]; group

/-- Skew left distributivity for `descendantMul` over multiplication in `G`. -/
theorem descendantMul_mul (x y z : G) :
    descendantMul x (y * z) = descendantMul x y * x⁻¹ * descendantMul x z := by
  simp only [descendantMul_def]; group

/-- If `rbOp x` commutes with `y`, then `descendantMul x y = x * y`. -/
theorem descendantMul_of_commute {x y : G} (h : Commute (rbOp x) y) :
    descendantMul x y = x * y := by
  rw [descendantMul_def, mul_assoc x (rbOp x) y, h.eq, ← mul_assoc x y (rbOp x),
    mul_inv_cancel_right]

end DescendantOp

section CommDescendant
variable {G : Type*} [CommGroupClass G]

/-- On a commutative Rota–Baxter group, `descendantMul` coincides with `*`. -/
@[simp, grind =] theorem descendantMul_eq_mul (x y : G) : descendantMul x y = x * y :=
  descendantMul_of_commute (Commute.all _ _)

/-- On a commutative Rota–Baxter group, `descendantInv` coincides with `⁻¹`. -/
@[simp, grind =] theorem descendantInv_eq_inv (x : G) : descendantInv x = x⁻¹ := by
  rw [descendantInv_def, mul_comm (rbOp x)⁻¹ x⁻¹, mul_assoc, inv_mul_cancel, mul_one]

end CommDescendant

/-- Wrapper equipping `G` with the Bardakov–Gubarev descendant group law `descendantMul`. -/
@[ext] structure Descendant (G : Type*) where
  /-- The underlying element of `G`. -/
  val : G

namespace Descendant
section Carrier
variable {G : Type*}

/-- Embed an element of `G` into `Descendant G`. -/
@[expose] def ofVal (x : G) : Descendant G := ⟨x⟩

lemma ofVal_def (x : G) : (ofVal x : Descendant G) = ⟨x⟩ := rfl

@[simp, grind =] lemma val_ofVal (x : G) : (ofVal x : Descendant G).val = x := rfl

@[simp, grind =] lemma ofVal_val (x : Descendant G) : ofVal x.val = x := rfl

/-- Underlying equivalence `Descendant G ≃ G`. -/
@[expose] def equiv : Descendant G ≃ G := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equiv_apply (x : Descendant G) : equiv x = x.val := rfl

@[simp, grind =] lemma equiv_symm_apply (x : G) : (equiv (G := G)).symm x = ofVal x := rfl

/-- Decidable equality transferred from `G` to `Descendant G`. -/
instance instDecidableEq [DecidableEq G] : DecidableEq (Descendant G) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ⟨Descendant.ext, congrArg val⟩

/-- `Finite` instance transferred from `G` to `Descendant G`. -/
instance instFinite [Finite G] : Finite (Descendant G) := Finite.of_equiv G equiv.symm

/-- `Fintype` instance transferred from `G` to `Descendant G`. -/
instance instFintype [Fintype G] : Fintype (Descendant G) := Fintype.ofEquiv G equiv.symm

end Carrier

section Group
variable {G : Type*} [GroupClass G]

/-- The Bardakov–Gubarev descendant group structure on `Descendant G`. -/
instance instGroup : Group (Descendant G) where
  mul a b := ⟨descendantMul a.val b.val⟩
  one := ⟨1⟩
  inv a := ⟨descendantInv a.val⟩
  mul_assoc a b c := Descendant.ext (descendantMul_assoc a.val b.val c.val)
  one_mul a := Descendant.ext (one_descendantMul a.val)
  mul_one a := Descendant.ext (descendantMul_one a.val)
  inv_mul_cancel a := Descendant.ext (descendantInv_descendantMul a.val)

@[simp, grind =] lemma val_one : (1 : Descendant G).val = 1 := rfl

@[simp, grind =] lemma val_mul (a b : Descendant G) :
    (a * b).val = descendantMul a.val b.val := rfl

@[simp, grind =] lemma val_inv (a : Descendant G) : a⁻¹.val = descendantInv a.val := rfl

@[simp, grind =] lemma ofVal_one : (ofVal (1 : G) : Descendant G) = 1 := rfl

@[simp, grind =] lemma ofVal_mul (a b : G) :
    (ofVal (descendantMul a b) : Descendant G) = ofVal a * ofVal b := rfl

@[simp, grind =] lemma ofVal_inv (a : G) :
    (ofVal (descendantInv a) : Descendant G) = (ofVal a)⁻¹ := rfl

end Group

section CommGroup
variable {G : Type*} [CommGroupClass G]

/-- Multiplicative isomorphism `Descendant G ≃* G` when `G` is commutative. -/
@[expose] def mulEquivOfComm : Descendant G ≃* G where
  toEquiv := equiv
  map_mul' _ _ := by simp

@[simp, grind =] lemma mulEquivOfComm_apply (x : Descendant G) : mulEquivOfComm x = x.val := rfl

@[simp, grind =] lemma mulEquivOfComm_symm_apply (x : G) :
    (mulEquivOfComm (G := G)).symm x = ofVal x := rfl

end CommGroup
end Descendant

variable (G : Type*) [GroupClass G] in
/-- The Rota–Baxter operator `rbOp` as a group homomorphism `Descendant G →* G`. -/
@[expose] def rbOpDescendantHom : Descendant G →* G where
  toFun x := rbOp x.val
  map_one' := rbOp_one
  map_mul' _ _ := by simp

@[simp, grind =] lemma rbOpDescendantHom_apply {G : Type*} [GroupClass G] (x : Descendant G) :
    rbOpDescendantHom G x = rbOp x.val := rfl

namespace Hom
variable {G₁ G₂ : Type*} [GroupClass G₁] [GroupClass G₂]

/-- Group homomorphism `Descendant G₁ →* Descendant G₂` induced by `φ : Hom G₁ G₂`. -/
@[expose] def toDescendantHom (φ : Hom G₁ G₂) : Descendant G₁ →* Descendant G₂ where
  toFun x := ⟨φ x.val⟩
  map_one' := Descendant.ext (map_one φ)
  map_mul' _ _ := Descendant.ext (by simp [descendantMul_def])

@[simp, grind =] lemma toDescendantHom_apply (φ : Hom G₁ G₂) (x : Descendant G₁) :
    (φ.toDescendantHom x).val = φ x.val := rfl
end Hom

namespace Equiv
variable {G₁ G₂ : Type*} [GroupClass G₁] [GroupClass G₂]

/-- Group isomorphism `Descendant G₁ ≃* Descendant G₂` induced by `e : Equiv G₁ G₂`. -/
@[expose] def toDescendantMulEquiv (e : Equiv G₁ G₂) : Descendant G₁ ≃* Descendant G₂ where
  toFun x := ⟨e x.val⟩
  invFun y := ⟨e.symm y.val⟩
  left_inv x := Descendant.ext (e.symm_apply_apply x.val)
  right_inv y := Descendant.ext (e.apply_symm_apply y.val)
  map_mul' _ _ := Descendant.ext (by simp [descendantMul_def])

@[simp, grind =] lemma toDescendantMulEquiv_apply (e : Equiv G₁ G₂) (x : Descendant G₁) :
    (e.toDescendantMulEquiv x).val = e x.val := rfl

@[simp, grind =] lemma toDescendantMulEquiv_symm_apply (e : Equiv G₁ G₂) (y : Descendant G₂) :
    (e.toDescendantMulEquiv.symm y).val = e.symm y.val := rfl
end Equiv

end RotaBaxterGroup

namespace QuotientGroup
variable {G : Type*} [RotaBaxterGroup.GroupClass G] (N : Subgroup G) [N.Normal]
  [N.IsRotaBaxterInvariant]

/-- The quotient projection `G → G ⧸ N` intertwines `descendantMul`. -/
theorem mk_descendantMul (x y : G) :
    QuotientGroup.mk (s := N) (RotaBaxterGroup.descendantMul x y) =
      RotaBaxterGroup.descendantMul (QuotientGroup.mk (s := N) x)
        (QuotientGroup.mk (s := N) y) := by
  simp [RotaBaxterGroup.descendantMul_def]

end QuotientGroup

/-! ### 2. Extensions of Skew Left Braces -/

namespace SkewLeftBrace

/-- A *skew left brace extension* `0 → I → E → H → 0` is an `AddGroupExtension I E H` whose
inclusion `inl` and projection `rightHom` also preserve the multiplicative circle operation `*`. -/
structure Extension (I E H : Type*) [SkewLeftBrace I] [SkewLeftBrace E] [SkewLeftBrace H]
    extends AddGroupExtension I E H where
  /-- Compatibility of `inl` with circle multiplication `*`. -/
  inl_mul' (a b : I) : inl (a * b) = inl a * inl b
  /-- Compatibility of `rightHom` with circle multiplication `*`. -/
  rightHom_mul' (x y : E) : rightHom (x * y) = rightHom x * rightHom y

namespace Extension
variable {I E E' H : Type*} [SkewLeftBrace I] [SkewLeftBrace E] [SkewLeftBrace E']
  [SkewLeftBrace H]

/-- Compatibility of `S.inl` with `*`. -/
@[simp] lemma inl_mul (S : Extension I E H) (a b : I) : S.inl (a * b) = S.inl a * S.inl b :=
  S.inl_mul' a b

/-- Compatibility of `S.rightHom` with `*`. -/
@[simp] lemma rightHom_mul (S : Extension I E H) (x y : E) :
    S.rightHom (x * y) = S.rightHom x * S.rightHom y := S.rightHom_mul' x y

/-- Inclusion morphism `I → E` as a `SkewLeftBraceHom`. -/
@[expose] def inlBraceHom (S : Extension I E H) : SkewLeftBraceHom I E where
  toAddMonoidHom := S.inl
  map_one' := by
    change S.inl 1 = 1
    rw [SkewLeftBrace.one_eq_zero, map_zero, SkewLeftBrace.one_eq_zero]
  map_mul' := S.inl_mul'

/-- Projection morphism `E → H` as a `SkewLeftBraceHom`. -/
@[expose] def rightBraceHom (S : Extension I E H) : SkewLeftBraceHom E H where
  toAddMonoidHom := S.rightHom
  map_one' := by
    change S.rightHom 1 = 1
    rw [SkewLeftBrace.one_eq_zero, map_zero, SkewLeftBrace.one_eq_zero]
  map_mul' := S.rightHom_mul'

@[simp, grind =] lemma inlBraceHom_apply (S : Extension I E H) (a : I) :
    S.inlBraceHom a = S.inl a := rfl

@[simp, grind =] lemma rightBraceHom_apply (S : Extension I E H) (x : E) :
    S.rightBraceHom x = S.rightHom x := rfl

/-- Equivalence of skew left brace extensions `S` and `S'`. -/
structure Equiv (S : Extension I E H) (S' : Extension I E' H) extends E ≃+ E' where
  /-- Commutativity of the left inclusion square. -/
  inl_comm' (a : I) : toAddEquiv (S.inl a) = S'.inl a
  /-- Commutativity of the right projection square. -/
  rightHom_comm' (x : E) : S'.rightHom (toAddEquiv x) = S.rightHom x
  /-- Compatibility of the isomorphism with circle multiplication `*`. -/
  map_mul' (x y : E) : toFun (x * y) = toFun x * toFun y

namespace Equiv
variable {S : Extension I E H} {S' : Extension I E' H}

/-- `EquivLike` instance on `SkewLeftBrace.Extension.Equiv S S'`. -/
instance instEquivLike : EquivLike (Equiv S S') E E' where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- `AddEquivClass` instance on `SkewLeftBrace.Extension.Equiv S S'`. -/
instance instAddEquivClass : AddEquivClass (Equiv S S') E E' where
  map_add e := e.map_add'

/-- `MulEquivClass` instance on `SkewLeftBrace.Extension.Equiv S S'`. -/
instance instMulEquivClass : MulEquivClass (Equiv S S') E E' where
  map_mul e := e.map_mul'

@[simp, grind =] lemma map_inl (e : Equiv S S') (a : I) : e (S.inl a) = S'.inl a := e.inl_comm' a

@[simp, grind =] lemma rightHom_map (e : Equiv S S') (x : E) :
    S'.rightHom (e x) = S.rightHom x := e.rightHom_comm' x

/-- Underlying `AddGroupExtension.Equiv` of a `SkewLeftBrace.Extension.Equiv`. -/
@[expose] def toAddGroupExtEquiv (e : Equiv S S') :
    S.toAddGroupExtension.Equiv S'.toAddGroupExtension where
  toAddEquiv := e.toAddEquiv
  inl_comm := funext e.inl_comm'
  rightHom_comm := funext e.rightHom_comm'

/-- Convert a `SkewLeftBrace.Extension.Equiv S S'` into a `SkewLeftBraceEquiv E E'`. -/
@[expose] def toBraceEquiv (e : Equiv S S') : SkewLeftBraceEquiv E E' where
  toAddEquiv := e.toAddEquiv
  map_mul' := e.map_mul'

@[simp, grind =] lemma toBraceEquiv_apply (e : Equiv S S') (x : E) : e.toBraceEquiv x = e x := rfl

end Equiv
end Extension
end SkewLeftBrace

/-! ### 3. Bardakov–Gubarev Skew Left Brace of a Rota–Baxter Group -/

namespace RotaBaxterGroup

/-- Wrapper realizing any Rota–Baxter group `(G, rbOp)` as the Bardakov–Gubarev `SkewLeftBrace`
`(G, ·, ∘_{R_G})`, with `+` corresponding to multiplication in `G` and `*` corresponding to
`descendantMul`. -/
@[ext] structure Brace (G : Type*) where
  /-- The underlying element of `Additive G`. -/
  toAdditive : Additive G

namespace Brace
section Carrier
variable {G : Type*}

/-- Embed an element of `G` into `RotaBaxterGroup.Brace G`. -/
@[expose] def ofMul (x : G) : Brace G := ⟨Additive.ofMul x⟩

/-- Extract the underlying element of `G` from `RotaBaxterGroup.Brace G`. -/
@[expose] def toMul (x : Brace G) : G := Additive.toMul x.toAdditive

@[simp, grind =] lemma toMul_ofMul (x : G) : (ofMul x : Brace G).toMul = x := rfl

@[simp, grind =] lemma ofMul_toMul (x : Brace G) : ofMul x.toMul = x := by cases x; rfl

end Carrier

section Group
variable {G : Type*} [Group G]

/-- Additive group structure on `Brace G` transported from `(G, *)`. -/
instance instAddGroup : AddGroup (Brace G) where
  add a b := ofMul (a.toMul * b.toMul)
  zero := ofMul 1
  neg a := ofMul a.toMul⁻¹
  sub a b := ofMul (a.toMul * b.toMul⁻¹)
  nsmul n a := ofMul (a.toMul ^ n)
  zsmul n a := ofMul (a.toMul ^ n)
  add_assoc a b c := Brace.ext (congrArg Additive.ofMul (mul_assoc _ _ _))
  zero_add a := Brace.ext (congrArg Additive.ofMul (one_mul _))
  add_zero a := Brace.ext (congrArg Additive.ofMul (mul_one _))
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel a := Brace.ext (congrArg Additive.ofMul (inv_mul_cancel _))
  nsmul_zero a := Brace.ext (congrArg Additive.ofMul (pow_zero a.toMul))
  nsmul_succ n a := Brace.ext (congrArg Additive.ofMul (pow_succ a.toMul n))
  zsmul_zero' a := Brace.ext (congrArg Additive.ofMul (zpow_zero a.toMul))
  zsmul_succ' n a := Brace.ext <| congrArg Additive.ofMul <| by
    change a.toMul ^ (n.succ : ℤ) = a.toMul ^ (n : ℤ) * a.toMul
    rw [Nat.cast_succ, zpow_add_one]
  zsmul_neg' n a := Brace.ext <| congrArg Additive.ofMul <| by
    change a.toMul ^ Int.negSucc n = (a.toMul ^ (n.succ : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast]

/-- Additive isomorphism `Brace G ≃+ Additive G`. -/
@[expose] def addEquiv : Brace G ≃+ Additive G where
  toFun := toAdditive
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =] lemma addEquiv_apply (x : Brace G) : addEquiv x = x.toAdditive := rfl

@[simp, grind =] lemma addEquiv_symm_apply (x : Additive G) :
    (addEquiv (G := G)).symm x = ⟨x⟩ := rfl

@[simp, grind =] lemma toMul_zero : (0 : Brace G).toMul = 1 := rfl

@[simp, grind =] lemma toMul_add (a b : Brace G) : (a + b).toMul = a.toMul * b.toMul := rfl

@[simp, grind =] lemma toMul_neg (a : Brace G) : (-a).toMul = a.toMul⁻¹ := rfl

@[simp, grind =] lemma toMul_sub (a b : Brace G) : (a - b).toMul = a.toMul * b.toMul⁻¹ := rfl

@[simp, grind =] lemma ofMul_one : (ofMul (1 : G) : Brace G) = 0 := rfl

@[simp, grind =] lemma ofMul_mul (a b : G) :
    (ofMul (a * b) : Brace G) = ofMul a + ofMul b := rfl

@[simp, grind =] lemma ofMul_inv (a : G) : (ofMul a⁻¹ : Brace G) = -(ofMul a) := rfl

end Group

section RBGroup
variable {G : Type*} [GroupClass G]

/-- Multiplicative circle group structure on `Brace G` given by `descendantMul`. -/
instance instGroup : Group (Brace G) where
  mul a b := ofMul (descendantMul a.toMul b.toMul)
  one := ofMul 1
  inv a := ofMul (descendantInv a.toMul)
  mul_assoc a b c := Brace.ext <| congrArg Additive.ofMul <|
    descendantMul_assoc a.toMul b.toMul c.toMul
  one_mul a := Brace.ext <| congrArg Additive.ofMul <| one_descendantMul a.toMul
  mul_one a := Brace.ext <| congrArg Additive.ofMul <| descendantMul_one a.toMul
  inv_mul_cancel a := Brace.ext <| congrArg Additive.ofMul <| descendantInv_descendantMul a.toMul

/-- The Bardakov–Gubarev `SkewLeftBrace` instance on `RotaBaxterGroup.Brace G`. -/
instance instSkewLeftBrace : SkewLeftBrace (Brace G) where
  mul_add a b c := Brace.ext <| congrArg Additive.ofMul <|
    descendantMul_mul a.toMul b.toMul c.toMul

@[simp, grind =] lemma toMul_one : (1 : Brace G).toMul = 1 := rfl

@[simp, grind =] lemma toMul_mul (a b : Brace G) :
    (a * b).toMul = descendantMul a.toMul b.toMul := rfl

@[simp, grind =] lemma toMul_inv (a : Brace G) : a⁻¹.toMul = descendantInv a.toMul := rfl

@[simp, grind =] lemma ofMul_descendantMul (a b : G) :
    (ofMul (descendantMul a b) : Brace G) = ofMul a * ofMul b := rfl

/-- Canonical multiplicative isomorphism `Brace G ≃* Descendant G`. -/
@[expose] def mulEquivDescendant : Brace G ≃* Descendant G where
  toFun x := ⟨x.toMul⟩
  invFun y := ofMul y.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] lemma mulEquivDescendant_apply (x : Brace G) :
    (mulEquivDescendant x).val = x.toMul := rfl

/-- In `Brace G`, the `SkewLeftBrace.lambdaAddAut` action coincides with conjugation by `rbOp`. -/
theorem lambdaAddAut_toMul (x y : Brace G) :
    (SkewLeftBrace.lambdaAddAut x y).toMul =
      rbOp x.toMul * y.toMul * (rbOp x.toMul)⁻¹ := by
  simp [SkewLeftBrace.lambdaAddAut_apply, descendantMul_def, mul_assoc]

end RBGroup
end Brace

namespace Hom
variable {G₁ G₂ : Type*} [GroupClass G₁] [GroupClass G₂]

/-- Every Rota–Baxter group homomorphism induces a `SkewLeftBraceHom` on Bardakov–Gubarev skew left
braces. -/
@[expose] def toSkewLeftBraceHom (φ : Hom G₁ G₂) : SkewLeftBraceHom (Brace G₁) (Brace G₂) where
  toFun x := Brace.ofMul (φ x.toMul)
  map_zero' := Brace.ext <| congrArg Additive.ofMul (map_one φ)
  map_add' a b := Brace.ext <| congrArg Additive.ofMul (map_mul φ a.toMul b.toMul)
  map_one' := Brace.ext <| congrArg Additive.ofMul (map_one φ)
  map_mul' a b := Brace.ext <| congrArg Additive.ofMul (by simp [descendantMul_def])

@[simp, grind =] lemma toSkewLeftBraceHom_apply (φ : Hom G₁ G₂) (x : Brace G₁) :
    (φ.toSkewLeftBraceHom x).toMul = φ x.toMul := rfl

end Hom

namespace Equiv
variable {G₁ G₂ : Type*} [GroupClass G₁] [GroupClass G₂]

/-- Every Rota–Baxter group isomorphism induces a `SkewLeftBraceEquiv` on Bardakov–Gubarev skew
left braces. -/
@[expose] def toSkewLeftBraceEquiv (e : Equiv G₁ G₂) :
    SkewLeftBraceEquiv (Brace G₁) (Brace G₂) where
  toFun x := Brace.ofMul (e x.toMul)
  invFun y := Brace.ofMul (e.symm y.toMul)
  left_inv x := Brace.ext <| congrArg Additive.ofMul (e.symm_apply_apply x.toMul)
  right_inv y := Brace.ext <| congrArg Additive.ofMul (e.apply_symm_apply y.toMul)
  map_add' a b := Brace.ext <| congrArg Additive.ofMul (map_mul e a.toMul b.toMul)
  map_mul' a b := Brace.ext <| congrArg Additive.ofMul (by simp [descendantMul_def])

@[simp, grind =] lemma toSkewLeftBraceEquiv_apply (e : Equiv G₁ G₂) (x : Brace G₁) :
    (e.toSkewLeftBraceEquiv x).toMul = e x.toMul := rfl

end Equiv

namespace Brace

/-- Non-fullness counterexample for the Bardakov–Gubarev functor: on `Multiplicative (ZMod 3)`,
the trivial operator `R₁ = 1` and the identity operator `R₂ = id` induce isomorphic skew left
braces via the identity map, yet no skew left brace isomorphism `e` between them commutes with the
Rota–Baxter operators (`e (rbOp x) = rbOp (e x)`), and `Equiv (WithOp R₁ hR₁) (WithOp R₂ hR₂)` is
empty. -/
theorem exists_skewLeftBraceEquiv_not_commute_rbOp :
    ∃ (R₁ R₂ : Multiplicative (ZMod 3) → Multiplicative (ZMod 3))
      (hR₁ : Group.IsRotaBaxterOp R₁) (hR₂ : Group.IsRotaBaxterOp R₂),
      Nonempty (SkewLeftBraceEquiv (Brace (WithOp R₁ hR₁)) (Brace (WithOp R₂ hR₂))) ∧
      (¬ ∃ e : SkewLeftBraceEquiv (Brace (WithOp R₁ hR₁)) (Brace (WithOp R₂ hR₂)),
        ∀ x : WithOp R₁ hR₁,
          (e (ofMul (rbOp x))).toMul = rbOp (e (ofMul x)).toMul) ∧
      IsEmpty (RotaBaxterGroup.Equiv (WithOp R₁ hR₁) (WithOp R₂ hR₂)) := by
  let R₁ : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) := fun _ ↦ 1
  let R₂ : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) := id
  have hR₁ : Group.IsRotaBaxterOp R₁ := Group.isRotaBaxterOp_const_one
  have hR₂ : Group.IsRotaBaxterOp R₂ := (MonoidHom.id (Multiplicative (ZMod 3))).isRotaBaxterOp
  refine ⟨R₁, R₂, hR₁, hR₂, ⟨?_⟩, ?_, ⟨fun f ↦ ?_⟩⟩
  · refine
      { toFun := fun x ↦ ofMul ⟨x.toMul.val⟩
        invFun := fun y ↦ ofMul ⟨y.toMul.val⟩
        left_inv := fun x ↦ Brace.ext (by cases x; rfl)
        right_inv := fun y ↦ Brace.ext (by cases y; rfl)
        map_add' := fun _ _ ↦ rfl
        map_mul' := fun a b ↦ Brace.ext <| congrArg Additive.ofMul <| by
          apply WithOp.ext
          change a.toMul.val * R₁ a.toMul.val * b.toMul.val * (R₁ a.toMul.val)⁻¹ =
            a.toMul.val * R₂ a.toMul.val * b.toMul.val * (R₂ a.toMul.val)⁻¹
          simp only [R₁, R₂, id_eq, mul_one, inv_one]
          rw [mul_assoc (a.toMul.val * a.toMul.val) b.toMul.val,
            mul_comm b.toMul.val (a.toMul.val)⁻¹, ← mul_assoc, mul_inv_cancel_right] }
  · rintro ⟨e, he⟩
    let x₁ : WithOp R₁ hR₁ := ⟨Multiplicative.ofAdd (1 : ZMod 3)⟩
    have hx := he x₁
    have hrb1 : rbOp x₁ = 1 := rfl
    rw [hrb1, ofMul_one, SkewLeftBraceEquiv.map_zero, toMul_zero] at hx
    have hrb2 : rbOp (e (ofMul x₁)).toMul = (e (ofMul x₁)).toMul := rfl
    rw [hrb2] at hx
    have hx3 : e (ofMul x₁) = 0 := by
      rw [← ofMul_toMul (e (ofMul x₁)), ← hx, ofMul_one]
    have hx1_eq : (ofMul x₁ : Brace (WithOp R₁ hR₁)) = 0 :=
      e.toAddEquiv.injective (by simpa [SkewLeftBraceEquiv.map_zero] using hx3)
    have hval : (1 : ZMod 3) = 0 := congrArg (fun z ↦ Multiplicative.toAdd z.toMul.val) hx1_eq
    revert hval; decide
  · let x₁ : WithOp R₁ hR₁ := ⟨Multiplicative.ofAdd (1 : ZMod 3)⟩
    have hf := f.map_rbOp x₁
    have hrb1 : rbOp x₁ = 1 := rfl
    have hrb2 : rbOp (f x₁) = f x₁ := rfl
    rw [hrb1, map_one, hrb2] at hf
    have hx1 : x₁ = 1 := f.injective (by simpa [map_one] using hf.symm)
    have hval : (1 : ZMod 3) = 0 := congrArg (fun z : WithOp R₁ hR₁ ↦
      Multiplicative.toAdd z.val) hx1
    revert hval; decide

end Brace
end RotaBaxterGroup

/-! ### 4. Complete Additive Groups and Bardakov–Gubarev Unique Operator Reconstruction -/

namespace Group

/-- Uniqueness of Rota–Baxter operators inducing a given descendant multiplication on a group with
trivial center. -/
theorem rbOp_eq_of_descendantMul_eq {G : Type*} [Group G] (hZ : Subgroup.center G = ⊥)
    {R₁ R₂ : G → G}
    (heq : ∀ x y : G, x * R₁ x * y * (R₁ x)⁻¹ = x * R₂ x * y * (R₂ x)⁻¹) : R₁ = R₂ := by
  funext x
  have hmem : (R₂ x)⁻¹ * R₁ x ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro y
    have hxy' : x * (R₁ x * y * (R₁ x)⁻¹) = x * (R₂ x * y * (R₂ x)⁻¹) := by
      simpa [mul_assoc] using heq x y
    have hconj := mul_left_cancel hxy'
    calc y * ((R₂ x)⁻¹ * R₁ x) = (R₂ x)⁻¹ * ((R₂ x * y * (R₂ x)⁻¹) * R₁ x) := by simp [mul_assoc]
      _ = (R₂ x)⁻¹ * ((R₁ x * y * (R₁ x)⁻¹) * R₁ x) := by rw [hconj]
      _ = (R₂ x)⁻¹ * R₁ x * y := by simp [mul_assoc]
  rw [hZ, Subgroup.mem_bot] at hmem
  exact (inv_mul_eq_one.mp hmem).symm

/-- Non-completeness witness: `Multiplicative (ZMod 2)` is abelian and nontrivial, hence not
complete. -/
theorem not_isComplete_zmod_two : ¬ Group.IsComplete (Multiplicative (ZMod 2)) := by
  intro h
  have h1 : Multiplicative.ofAdd (1 : ZMod 2) ∈ Subgroup.center (Multiplicative (ZMod 2)) :=
    Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g _
  rw [h.center_eq_bot, Subgroup.mem_bot] at h1
  have h0 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h1
  revert h0; decide

/-- Non-completeness witness: `Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)` has trivial center yet is
not complete (the factor-swap automorphism is outer). -/
theorem not_isComplete_perm_fin_three_prod :
    Subgroup.center (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) = ⊥ ∧
      ¬ Group.IsComplete (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) := by
  have hZ : Subgroup.center (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) = ⊥ := by
    rw [Subgroup.center_prod, Group.IsComplete.center_eq_bot (G := Equiv.Perm (Fin 3))]
    ext ⟨x, y⟩; simp
  refine ⟨hZ, fun hcomp ↦ ?_⟩
  let swapAut : MulAut (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) := MulEquiv.prodComm
  rcases hcomp.bijective_conj.2 swapAut with ⟨⟨a, b⟩, hab⟩
  have hpt := MulEquiv.congr_fun hab (Equiv.swap 0 1, 1)
  have hsnd := congrArg Prod.snd hpt
  simp only [MulAut.conj_apply, Prod.snd_mul, Prod.snd_inv, mul_one, mul_inv_cancel,
    swapAut] at hsnd
  revert hsnd; decide

end Group

namespace AddGroup

/-- An additive group `(B, +)` is *complete* if `Multiplicative B` is complete (`Group.IsComplete`).
-/
@[expose] def IsComplete (B : Type*) [AddGroup B] : Prop := Group.IsComplete (Multiplicative B)

lemma isComplete_def (B : Type*) [AddGroup B] :
    IsComplete B = Group.IsComplete (Multiplicative B) := rfl

@[simp, grind =] theorem isComplete_iff_multiplicative (B : Type*) [AddGroup B] :
    IsComplete B ↔ Group.IsComplete (Multiplicative B) := Iff.rfl

/-- Characterization of `AddGroup.IsComplete B` via trivial additive center and surjective additive
inner conjugation `AddAut.addConj`. -/
theorem isComplete_iff (B : Type*) [AddGroup B] :
    IsComplete B ↔ (∀ z : B, (∀ x : B, x + z = z + x) → z = 0) ∧
      Function.Surjective (AddAut.addConj (G := B)) := by
  rw [isComplete_iff_multiplicative, Group.isComplete_iff_center_eq_bot_and_innerAut_eq_top,
    MulAut.innerAut_def, MonoidHom.range_eq_top]
  refine and_congr ?_ ?_
  · rw [eq_bot_iff]
    refine ⟨fun h z hz ↦ ?_, fun h x hx ↦ ?_⟩
    · have hm : Multiplicative.ofAdd z ∈ Subgroup.center (Multiplicative B) :=
        Subgroup.mem_center_iff.mpr fun g ↦
          congrArg Multiplicative.ofAdd (hz (Multiplicative.toAdd g))
      exact congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp (h hm))
    · rw [Subgroup.mem_center_iff] at hx
      exact Subgroup.mem_bot.mpr <| congrArg Multiplicative.ofAdd <|
        h (Multiplicative.toAdd x) fun y ↦
          congrArg Multiplicative.toAdd (hx (Multiplicative.ofAdd y))
  · refine ⟨fun hsurj φ ↦ ?_, fun hsurj ψ ↦ ?_⟩
    · rcases hsurj (AddEquiv.toMultiplicative φ) with ⟨g, hg⟩
      refine ⟨Multiplicative.toAdd g, ?_⟩
      ext x
      exact congrArg Multiplicative.toAdd (MulEquiv.congr_fun hg (Multiplicative.ofAdd x))
    · rcases hsurj (AddEquiv.toMultiplicative.symm ψ) with ⟨g, hg⟩
      refine ⟨Multiplicative.ofAdd g, ?_⟩
      ext x
      exact congrArg Multiplicative.ofAdd (AddEquiv.congr_fun hg (Multiplicative.toAdd x))

end AddGroup

namespace SkewLeftBrace

/-- **Bardakov–Gubarev unique Rota–Baxter operator theorem**: every skew left brace `(B, +, *)`
whose additive group `(B, +)` is complete arises from a unique weight-$1$ Rota–Baxter operator `R`
on `Multiplicative B`. -/
theorem existsUnique_isRotaBaxterOp_of_isComplete {B : Type*} [SkewLeftBrace B]
    (hB : AddGroup.IsComplete B) :
    ∃! R : Multiplicative B → Multiplicative B,
      Group.IsRotaBaxterOp R ∧
        ∀ a b : B,
          Multiplicative.ofAdd a * R (Multiplicative.ofAdd a) * Multiplicative.ofAdd b *
            (R (Multiplicative.ofAdd a))⁻¹ = Multiplicative.ofAdd (a * b) := by
  let _ : Group.IsComplete (Multiplicative B) := hB
  let cEquiv := Group.conjMulEquiv (Multiplicative B)
  let lamMulHom : B →* MulAut (Multiplicative B) :=
    { toFun := fun a ↦ AddEquiv.toMultiplicative (SkewLeftBrace.lambdaAddAut a)
      map_one' := by
        ext x
        exact congrArg Multiplicative.ofAdd (SkewLeftBrace.lambdaFun_one (Multiplicative.toAdd x))
      map_mul' := fun a b ↦ by
        ext x
        exact congrArg Multiplicative.ofAdd
          (SkewLeftBrace.lambdaFun_mul a b (Multiplicative.toAdd x)) }
  let R : Multiplicative B → Multiplicative B := fun x ↦ cEquiv.symm (lamMulHom x.toAdd)
  have hconj : ∀ a b : B,
      R (Multiplicative.ofAdd a) * Multiplicative.ofAdd b * (R (Multiplicative.ofAdd a))⁻¹ =
        Multiplicative.ofAdd (SkewLeftBrace.lambdaFun a b) := by
    intro a b
    have hmul : MulAut.conj (cEquiv.symm (lamMulHom a)) = lamMulHom a := by
      rw [← Group.conjMulEquiv_apply (G := Multiplicative B), cEquiv.apply_symm_apply]
    have hpt := MulEquiv.congr_fun hmul (Multiplicative.ofAdd b)
    exact hpt
  have hdesc : ∀ a b : B,
      Multiplicative.ofAdd a * R (Multiplicative.ofAdd a) * Multiplicative.ofAdd b *
        (R (Multiplicative.ofAdd a))⁻¹ = Multiplicative.ofAdd (a * b) := by
    intro a b
    rw [mul_assoc (Multiplicative.ofAdd a), mul_assoc (Multiplicative.ofAdd a), hconj a b,
      ← ofAdd_add, ← SkewLeftBrace.mul_eq_add_lambdaFun]
  have hR : Group.IsRotaBaxterOp R := by
    intro x y
    have h1 := hdesc x.toAdd y.toAdd
    simp only [ofAdd_toAdd] at h1
    rw [h1]
    change cEquiv.symm (lamMulHom x.toAdd) * cEquiv.symm (lamMulHom y.toAdd) =
      cEquiv.symm (lamMulHom (x.toAdd * y.toAdd))
    rw [← map_mul, ← map_mul]
  refine ⟨R, ⟨hR, hdesc⟩, fun R' ⟨_, hdesc'⟩ ↦ ?_⟩
  exact Group.rbOp_eq_of_descendantMul_eq
    (Group.IsComplete.center_eq_bot (G := Multiplicative B)) fun x y ↦ by
      have h1 := hdesc' x.toAdd y.toAdd
      have h2 := hdesc x.toAdd y.toAdd
      simpa using h1.trans h2.symm

end SkewLeftBrace

end
