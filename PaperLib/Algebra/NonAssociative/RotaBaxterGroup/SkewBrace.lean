module

public import PaperLib.Algebra.NonAssociative.RotaBaxterGroup.Basic
public import PaperLib.Algebra.SkewBrace.Basic

import Mathlib.Tactic.Group

/-!
# Correspondence Between Relative Rota--Baxter Groups and Skew Left Braces

This module establishes the functorial correspondence between relative Rota--Baxter groups and
skew left braces (`SkewLeftBrace`, defined in `PaperLib.Algebra.SkewBrace.Basic`), following
Rathee--Singh:

- `PaperLib.RotaBaxter.RelRotaBaxterGroup.InducedSkewBrace R`: equips $H$ with a canonical
  `SkewLeftBrace` structure $(H, \cdot, \circ_R)$ where addition is the original group operation
  of $H$ and multiplication is the descendent operation $h_1 \circ_R h_2 = h_1 \phi_{R(h_1)}(h_2)$.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom.toSkewLeftBraceHom` and
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Equiv.toSkewLeftBraceEquiv`: functoriality of
  $R \mapsto H_R$ on homomorphisms and isomorphisms.
- `PaperLib.SkewLeftBrace.toRelRotaBaxterGroup A`: associates to any skew left brace
  $(A, +, \cdot)$ the relative Rota--Baxter group `(Multiplicative A, A, λ, id)`.
- `PaperLib.SkewLeftBrace.inducedToRelEquiv`: canonical skew left brace isomorphism
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.InducedSkewBrace`
  `(PaperLib.SkewLeftBrace.toRelRotaBaxterGroup A) ≃ A`.
- `PaperLib.SkewLeftBraceHom.toRelRotaBaxterHom` and
  `PaperLib.SkewLeftBraceEquiv.toRelRotaBaxterEquiv`: functoriality of
  $A \mapsto (A^{(+)}, A^{(\cdot)}, \lambda, \mathrm{id})$.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.IsBijective.equivToRel`: canonical isomorphism
  `(PaperLib.RotaBaxter.RelRotaBaxterGroup.InducedSkewBrace R).toRelRotaBaxterGroup ≃ R` for any
  bijective relative Rota--Baxter group.

## Main definitions

- `PaperLib.RotaBaxter.RelRotaBaxterGroup.InducedSkewBrace`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.InducedSkewBrace.equiv`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.InducedSkewBrace.toAdditiveEquiv`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.InducedSkewBrace.toDescendentMulEquiv`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.InducedSkewBrace.instSkewLeftBrace`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.InducedSkewBrace.instAddCommGroup`.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom.toSkewLeftBraceHom`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Equiv.toSkewLeftBraceEquiv`.
- `PaperLib.SkewLeftBrace.toRelRotaBaxterGroup`, `PaperLib.SkewLeftBrace.inducedToRelEquiv`,
  `PaperLib.SkewLeftBraceHom.toRelRotaBaxterHom`,
  `PaperLib.SkewLeftBraceEquiv.toRelRotaBaxterEquiv`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.IsBijective.equivToRel`.

## Main results

- `PaperLib.RotaBaxter.RelRotaBaxterGroup.InducedSkewBrace.lambdaFun_val`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.InducedSkewBrace.isTrivial_of_isTrivial`,
  `PaperLib.SkewLeftBrace.toRelRotaBaxterGroup_isBijective`.
- Evaluation lemmas for induced morphisms and equivalences (`toSkewLeftBraceHom_apply`,
  `toSkewLeftBraceEquiv_apply`, `toSkewLeftBraceEquiv_symm_apply`,
  `toRelRotaBaxterGroup_apply`, `toRelRotaBaxterGroup_act`, `inducedToRelEquiv_apply`,
  `inducedToRelEquiv_symm_apply`, `toRelRotaBaxterHom_fst`, `toRelRotaBaxterHom_snd`,
  `toRelRotaBaxterEquiv_fst`, `toRelRotaBaxterEquiv_snd`, `IsBijective.equivToRel_fst`,
  `IsBijective.equivToRel_snd`).

## References

- V. G. Bardakov and V. Gubarev, *Rota--Baxter groups, skew left braces, and the Yang--Baxter
  equation*, J. Algebra **596** (2022), 328--351, `doi:10.1016/j.jalgebra.2021.12.036`.
- N. Rathee and M. Singh, *Relative Rota--Baxter groups and skew left braces*, Forum Math. (2024),
  `doi:10.1515/forum-2024-0020`.
- F. Cedó, A. Smoktunowicz, and L. Vendramin, *Skew left braces of nilpotent type*, Proc. Lond.
  Math. Soc. (3) **118** (2018), no. 6, 1367--1392, `doi:10.1112/plms.12209`.

## Tags

relative Rota-Baxter group, skew left brace, descendent group, Yang-Baxter equation
-/

public section

open PaperLib.RotaBaxter
open PaperLib.RotaBaxter.RelRotaBaxterGroup
open SkewLeftBrace

namespace PaperLib

namespace RotaBaxter.RelRotaBaxterGroup

variable {H G K L : Type*} [Group H] [Group G] [Group K] [Group L]

/-- Type wrapper equipping $H$ with the **induced skew left brace** $(H, \cdot, \circ_R)$
determined by a relative Rota--Baxter group `R : RelRotaBaxterGroup H G`. Its additive group
operation `(+)` encodes the original multiplication on $H$ and its multiplicative group operation
`(*)` encodes the descendent operation $\circ_R$. -/
structure InducedSkewBrace (R : RelRotaBaxterGroup H G) where
  /-- Wrap an element of $H$ into `InducedSkewBrace R`. -/
  of ::
  /-- Extract the underlying element of $H$. -/
  val : H

namespace InducedSkewBrace

variable {R : RelRotaBaxterGroup H G}

@[ext]
theorem ext {x y : InducedSkewBrace R} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

variable (R) in
/-- Equivalence between `InducedSkewBrace R` and $H$. -/
def equiv : InducedSkewBrace R ≃ H :=
  ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem equiv_apply (x : InducedSkewBrace R) : equiv R x = x.val := by rfl

@[simp, grind =]
theorem equiv_symm_apply (h : H) : (equiv R).symm h = of h := by rfl

/-- Additive group structure on `InducedSkewBrace R` corresponding to $(H, \cdot)$. -/
instance instAddGroup : AddGroup (InducedSkewBrace R) where
  zero := of 1
  add x y := of (x.val * y.val)
  neg x := of x.val⁻¹
  sub x y := of (x.val * y.val⁻¹)
  nsmul n x := of (x.val ^ n)
  zsmul n x := of (x.val ^ n)
  add_assoc x y z := ext (mul_assoc x.val y.val z.val)
  zero_add x := ext (one_mul x.val)
  add_zero x := ext (mul_one x.val)
  neg_add_cancel x := ext (inv_mul_cancel x.val)
  sub_eq_add_neg _ _ := rfl
  nsmul_zero x := ext (pow_zero x.val)
  nsmul_succ n x := ext (by
    change x.val ^ (n + 1) = x.val ^ n * x.val
    exact pow_succ x.val n)
  zsmul_zero' x := ext (zpow_zero x.val)
  zsmul_succ' n x := ext (by
    change x.val ^ (Int.ofNat n.succ) = x.val ^ (Int.ofNat n) * x.val
    simp only [Int.ofNat_eq_natCast, zpow_natCast, pow_succ])
  zsmul_neg' n x := ext (by
    change x.val ^ (Int.negSucc n) = (x.val ^ (Int.ofNat n.succ))⁻¹
    rw [zpow_negSucc, Int.ofNat_eq_natCast, zpow_natCast])

@[simp, grind =]
theorem val_zero : (0 : InducedSkewBrace R).val = 1 := rfl

@[simp, grind =]
theorem val_add (x y : InducedSkewBrace R) : (x + y).val = x.val * y.val := rfl

@[simp, grind =]
theorem val_neg (x : InducedSkewBrace R) : (-x).val = x.val⁻¹ := rfl

@[simp, grind =]
theorem val_sub (x y : InducedSkewBrace R) : (x - y).val = x.val * y.val⁻¹ := rfl

/-- Additive group isomorphism between `InducedSkewBrace R` and `Additive H`. -/
def toAdditiveEquiv (R : RelRotaBaxterGroup H G) : InducedSkewBrace R ≃+ Additive H where
  toFun x := Additive.ofMul x.val
  invFun x := of x.toMul
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem toAdditiveEquiv_apply (x : InducedSkewBrace R) :
    toAdditiveEquiv R x = Additive.ofMul x.val := by
  rfl

@[simp, grind =]
theorem toAdditiveEquiv_symm_apply (x : Additive H) :
    (toAdditiveEquiv R).symm x = of x.toMul := by
  rfl

/-- Multiplicative group structure on `InducedSkewBrace R` corresponding to `Descendent R`. -/
instance instGroup : Group (InducedSkewBrace R) where
  one := of 1
  mul x y := of (x.val * R.act (R x.val) y.val)
  inv x := of (R.act (R x.val)⁻¹ x.val⁻¹)
  mul_assoc x y z := ext (by
    change (Descendent.of x.val * Descendent.of y.val * Descendent.of z.val).val =
      (Descendent.of x.val * (Descendent.of y.val * Descendent.of z.val)).val
    rw [mul_assoc])
  one_mul x := ext (by
    change (1 * Descendent.of x.val).val = x.val
    rw [one_mul])
  mul_one x := ext (by
    change (Descendent.of x.val * 1).val = x.val
    rw [mul_one])
  inv_mul_cancel x := ext (by
    change ((Descendent.of x.val)⁻¹ * Descendent.of x.val).val = 1
    rw [inv_mul_cancel, Descendent.val_one])

@[simp, grind =]
theorem val_one : (1 : InducedSkewBrace R).val = 1 := rfl

@[simp, grind =]
theorem val_mul (x y : InducedSkewBrace R) :
    (x * y).val = x.val * R.act (R x.val) y.val :=
  rfl

@[simp, grind =]
theorem val_inv (x : InducedSkewBrace R) :
    x⁻¹.val = R.act (R x.val)⁻¹ x.val⁻¹ :=
  rfl

/-- Multiplicative group isomorphism between `InducedSkewBrace R` and `Descendent R`. -/
def toDescendentMulEquiv (R : RelRotaBaxterGroup H G) :
    InducedSkewBrace R ≃* Descendent R where
  toFun x := Descendent.of x.val
  invFun x := of x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem toDescendentMulEquiv_apply (x : InducedSkewBrace R) :
    toDescendentMulEquiv R x = Descendent.of x.val := by
  rfl

@[simp, grind =]
theorem toDescendentMulEquiv_symm_apply (x : Descendent R) :
    (toDescendentMulEquiv R).symm x = of x.val := by
  rfl

/-- Every relative Rota--Baxter group `R : RelRotaBaxterGroup H G` induces a `SkewLeftBrace`
structure on `InducedSkewBrace R`. -/
instance instSkewLeftBrace : SkewLeftBrace (InducedSkewBrace R) where
  mul_add a b c := ext (by
    simp only [val_mul, val_add, val_sub, map_mul]
    group)

@[grind =]
theorem lambdaFun_val (a b : InducedSkewBrace R) :
    (SkewLeftBrace.lambdaFun a b).val = R.act (R a.val) b.val := by
  simp [SkewLeftBrace.lambdaFun_apply]

/-- When $H$ is abelian, the additive group of `InducedSkewBrace R` is commutative. -/
instance instAddCommGroup {H' : Type*} [CommGroup H'] (R' : RelRotaBaxterGroup H' G) :
    AddCommGroup (InducedSkewBrace R') :=
  { InducedSkewBrace.instAddGroup with
    add_comm := fun x y ↦ ext (mul_comm x.val y.val) }

/-- The skew left brace induced by a trivial relative Rota--Baxter group is trivial. -/
theorem isTrivial_of_isTrivial (hR : R.IsTrivial) :
    SkewLeftBrace.IsTrivial (InducedSkewBrace R) := by
  intro a b
  ext
  simp [val_mul, val_add, (R.isTrivial_iff.mp hR) (R a.val) b.val]

/-- `InducedSkewBrace R` is nontrivial whenever $H$ is nontrivial. -/
instance instNontrivial [Nontrivial H] : Nontrivial (InducedSkewBrace R) :=
  (equiv R).symm.injective.nontrivial

/-- `InducedSkewBrace R` is finite whenever $H$ is finite. -/
instance instFinite [Finite H] : Finite (InducedSkewBrace R) :=
  Finite.of_equiv H (equiv R).symm

/-- `Fintype` structure on `InducedSkewBrace R` inherited from $H$. -/
instance instFintype [Fintype H] : Fintype (InducedSkewBrace R) :=
  Fintype.ofEquiv H (equiv R).symm

end InducedSkewBrace

/-- A homomorphism of relative Rota--Baxter groups induces a homomorphism of the induced skew left
braces. -/
def Hom.toSkewLeftBraceHom {R : RelRotaBaxterGroup H G} {S : RelRotaBaxterGroup K L}
    (f : Hom R S) :
    SkewLeftBraceHom (InducedSkewBrace R) (InducedSkewBrace S) where
  toFun x := InducedSkewBrace.of (f.fst x.val)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [f.map_act, f.map_rb]

@[simp, grind =]
theorem Hom.toSkewLeftBraceHom_apply {R : RelRotaBaxterGroup H G} {S : RelRotaBaxterGroup K L}
    (f : Hom R S) (x : InducedSkewBrace R) :
    (Hom.toSkewLeftBraceHom f x).val = f.fst x.val := by
  rfl

/-- An isomorphism of relative Rota--Baxter groups induces an isomorphism of the induced skew left
braces. -/
def Equiv.toSkewLeftBraceEquiv {R : RelRotaBaxterGroup H G} {S : RelRotaBaxterGroup K L}
    (e : Equiv R S) :
    SkewLeftBraceEquiv (InducedSkewBrace R) (InducedSkewBrace S) where
  toFun x := InducedSkewBrace.of (e.fst x.val)
  invFun y := InducedSkewBrace.of (e.fst.symm y.val)
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_add' x y := by ext; simp
  map_mul' x y := by ext; simp [e.map_act, e.map_rb]

@[simp, grind =]
theorem Equiv.toSkewLeftBraceEquiv_apply {R : RelRotaBaxterGroup H G}
    {S : RelRotaBaxterGroup K L} (e : Equiv R S) (x : InducedSkewBrace R) :
    (Equiv.toSkewLeftBraceEquiv e x).val = e.fst x.val := by
  rfl

@[simp, grind =]
theorem Equiv.toSkewLeftBraceEquiv_symm_apply {R : RelRotaBaxterGroup H G}
    {S : RelRotaBaxterGroup K L} (e : Equiv R S) (y : InducedSkewBrace S) :
    ((Equiv.toSkewLeftBraceEquiv e).symm y).val = e.fst.symm y.val := by
  rfl

end RotaBaxter.RelRotaBaxterGroup

namespace SkewLeftBrace

variable (A : Type*) [SkewLeftBrace A]

/-- The relative Rota--Baxter group `(A^{(+)}, A^{(·)}, λ, id)` associated to a skew left brace
`A`. -/
def toRelRotaBaxterGroup : RelRotaBaxterGroup (Multiplicative A) A where
  act :=
    { toFun a :=
        { toFun x := Multiplicative.ofAdd (lambdaFun a x.toAdd)
          invFun x := Multiplicative.ofAdd (lambdaFun a⁻¹ x.toAdd)
          left_inv x := Multiplicative.toAdd.injective (lambdaFun_inv_self a x.toAdd)
          right_inv x := Multiplicative.toAdd.injective (lambdaFun_self_inv a x.toAdd)
          map_mul' x y := Multiplicative.toAdd.injective (lambdaFun_add a x.toAdd y.toAdd) }
      map_one' := by
        ext x
        exact lambdaFun_one x.toAdd
      map_mul' a b := by
        ext x
        exact lambdaFun_mul a b x.toAdd }
  toFun x := x.toAdd
  map_mul_act' x y := by
    change x.toAdd * y.toAdd = x.toAdd + lambdaFun x.toAdd y.toAdd
    exact mul_eq_add_lambdaFun x.toAdd y.toAdd

@[simp, grind =]
theorem toRelRotaBaxterGroup_apply (x : Multiplicative A) :
    toRelRotaBaxterGroup A x = x.toAdd := by
  rfl

@[simp, grind =]
theorem toRelRotaBaxterGroup_act (a : A) (x : Multiplicative A) :
    ((toRelRotaBaxterGroup A).act a x).toAdd = lambdaFun a x.toAdd := by
  rfl

/-- The relative Rota--Baxter group associated to a skew left brace is bijective. -/
theorem toRelRotaBaxterGroup_isBijective : (toRelRotaBaxterGroup A).IsBijective :=
  Multiplicative.toAdd.bijective

/-- The skew left brace induced by `(A^{(+)}, A^{(·)}, λ, id)` is canonically isomorphic to `A`.
-/
def inducedToRelEquiv :
    SkewLeftBraceEquiv
      (RotaBaxter.RelRotaBaxterGroup.InducedSkewBrace (toRelRotaBaxterGroup A)) A where
  toFun x := x.val.toAdd
  invFun a := RotaBaxter.RelRotaBaxterGroup.InducedSkewBrace.of (Multiplicative.ofAdd a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    change (x.val.toAdd + lambdaFun x.val.toAdd y.val.toAdd : A) = x.val.toAdd * y.val.toAdd
    exact (mul_eq_add_lambdaFun x.val.toAdd y.val.toAdd).symm

@[simp, grind =]
theorem inducedToRelEquiv_apply
    (x : RotaBaxter.RelRotaBaxterGroup.InducedSkewBrace (toRelRotaBaxterGroup A)) :
    inducedToRelEquiv A x = x.val.toAdd := by
  rfl

@[simp, grind =]
theorem inducedToRelEquiv_symm_apply (a : A) :
    ((inducedToRelEquiv A).symm a).val = Multiplicative.ofAdd a := by
  rfl

end SkewLeftBrace

namespace SkewLeftBraceHom

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- A homomorphism of skew left braces induces a homomorphism of the corresponding relative
Rota--Baxter groups `(A^{(+)}, A^{(·)}, λ, id) → (B^{(+)}, B^{(·)}, λ, id)`. -/
def toRelRotaBaxterHom (f : SkewLeftBraceHom A B) :
    RelRotaBaxterGroup.Hom (SkewLeftBrace.toRelRotaBaxterGroup A)
      (SkewLeftBrace.toRelRotaBaxterGroup B) where
  fst :=
    { toFun x := Multiplicative.ofAdd (f x.toAdd)
      map_one' := by simp
      map_mul' x y := by simp }
  snd := f.toMonoidHom
  map_rb' _ := rfl
  map_act' a x := by
    apply Multiplicative.toAdd.injective
    exact f.map_lambdaFun a x.toAdd

@[simp, grind =]
theorem toRelRotaBaxterHom_fst (f : SkewLeftBraceHom A B) (x : Multiplicative A) :
    ((toRelRotaBaxterHom f).fst x).toAdd = f x.toAdd := by
  rfl

@[simp, grind =]
theorem toRelRotaBaxterHom_snd (f : SkewLeftBraceHom A B) (a : A) :
    (toRelRotaBaxterHom f).snd a = f a := by
  rfl

end SkewLeftBraceHom

namespace SkewLeftBraceEquiv

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- An isomorphism of skew left braces induces an isomorphism of the corresponding relative
Rota--Baxter groups. -/
def toRelRotaBaxterEquiv (e : SkewLeftBraceEquiv A B) :
    RelRotaBaxterGroup.Equiv (SkewLeftBrace.toRelRotaBaxterGroup A)
      (SkewLeftBrace.toRelRotaBaxterGroup B) where
  fst :=
    { toFun x := Multiplicative.ofAdd (e x.toAdd)
      invFun y := Multiplicative.ofAdd (e.symm y.toAdd)
      left_inv x := by simp
      right_inv y := by simp
      map_mul' x y := by simp }
  snd := e.toMulEquiv
  map_rb' _ := rfl
  map_act' a x := by
    apply Multiplicative.toAdd.injective
    exact e.map_lambdaFun a x.toAdd

@[simp, grind =]
theorem toRelRotaBaxterEquiv_fst (e : SkewLeftBraceEquiv A B) (x : Multiplicative A) :
    ((toRelRotaBaxterEquiv e).fst x).toAdd = e x.toAdd := by
  rfl

@[simp, grind =]
theorem toRelRotaBaxterEquiv_snd (e : SkewLeftBraceEquiv A B) (a : A) :
    (toRelRotaBaxterEquiv e).snd a = e a := by
  rfl

end SkewLeftBraceEquiv

namespace RotaBaxter.RelRotaBaxterGroup

/-- For a bijective relative Rota--Baxter group `R : RelRotaBaxterGroup H G`, `R` is canonically
isomorphic to `SkewLeftBrace.toRelRotaBaxterGroup (InducedSkewBrace R)`. -/
noncomputable def IsBijective.equivToRel {H G : Type*} [Group H] [Group G]
    {R : RelRotaBaxterGroup H G} (hR : R.IsBijective) :
    Equiv (SkewLeftBrace.toRelRotaBaxterGroup (InducedSkewBrace R)) R where
  fst :=
    { toFun x := x.toAdd.val
      invFun h := Multiplicative.ofAdd (InducedSkewBrace.of h)
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl }
  snd := (InducedSkewBrace.toDescendentMulEquiv R).trans hR.descendentMulEquiv
  map_rb' _ := rfl
  map_act' a h := InducedSkewBrace.lambdaFun_val a h.toAdd

/-- First component of `IsBijective.equivToRel` on `Multiplicative (InducedSkewBrace R)`. -/
@[simp, grind =]
theorem IsBijective.equivToRel_fst {H G : Type*} [Group H] [Group G]
    {R : RelRotaBaxterGroup H G} (hR : R.IsBijective)
    (x : Multiplicative (InducedSkewBrace R)) :
    (equivToRel hR).fst x = x.toAdd.val := by
  rfl

/-- Second component of `IsBijective.equivToRel` on `InducedSkewBrace R`. -/
@[simp, grind =]
theorem IsBijective.equivToRel_snd {H G : Type*} [Group H] [Group G]
    {R : RelRotaBaxterGroup H G} (hR : R.IsBijective) (x : InducedSkewBrace R) :
    (equivToRel hR).snd x = R x.val := by
  rfl

end RotaBaxter.RelRotaBaxterGroup

end PaperLib
