module

public import PaperLib.Algebra.NonAssociative.RotaBaxterGroup.Basic
public import PaperLib.Algebra.SkewBrace.RotaBaxter
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Center

import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Typeclasses, Subgroups, Morphisms, and Quotients of Rota–Baxter Groups

This module develops the bundled typeclass, morphism, subgroup, quotient, and direct-product
hierarchy for **Rota–Baxter groups of weight $1$** following Guo, Lang, and Sheng (*Adv. Math.*
387, 2021), building directly on `Group.IsRotaBaxterOp` and `RotaBaxterGroup`:

- **Abelian characterization** (`Group.isRotaBaxterOp_iff_isMulHom`,
  `Group.IsRotaBaxterOp.toMonoidHom`, `MonoidHom.isRotaBaxterOp`): on a commutative group,
  weight-$1$ Rota–Baxter operators coincide with group endomorphisms.
- **Typeclasses and wrappers** (`RotaBaxterGroup.GroupClass`, `RotaBaxterGroup.CommGroupClass`,
  `RotaBaxterGroup.ofGroupClass`, `RotaBaxterGroup.WithOp`, `RotaBaxterGroup.MultiplicativeOp`):
  typeclasses extending `Group` and `CommGroup`, canonical projection to `RotaBaxterGroup G`, a
  wrapper equipping any group with a verified Rota–Baxter operator, and an
  additive-to-multiplicative wrapper realizing any abelian group $(I, +)$ with an additive
  endomorphism $R_I : I \to+ I$ as a commutative Rota–Baxter group.
- **Subgroups, morphisms, isomorphisms, and automorphisms** (`RotaBaxterGroup.Subgroup`,
  `RotaBaxterGroup.Hom`, `RotaBaxterGroup.Equiv`, `RotaBaxterGroup.Aut`): complete lattice of
  Rota–Baxter subgroups, subtype and center constructions, morphisms and isomorphisms commuting with
  `rbOp`, kernels and ranges, `ofBijective`, and the automorphism group `RotaBaxterGroup.Aut G`.
- **Normal invariant quotients and products** (`Subgroup.IsRotaBaxterInvariant`,
  `QuotientGroup.instRotaBaxterGroupClass`, `QuotientGroup.mkRotaBaxterHom`,
  `QuotientGroup.liftRotaBaxterHom`, `Prod.instRotaBaxterGroupClass`,
  `Pi.instRotaBaxterGroupClass`): induced Rota–Baxter structures on coset quotients $G / N$ by
  normal $R$-invariant subgroups with universal factorization, and direct products.
- **Non-abelian endomorphism witness** (`RotaBaxterGroup.exists_mulHom_not_isRotaBaxterOp`): on
  `Equiv.Perm (Fin 3)`, the identity endomorphism is not a Rota–Baxter operator of weight $1$.

## Main declarations

- `Group.isRotaBaxterOp_iff_isMulHom`, `Group.IsRotaBaxterOp.toMonoidHom`,
  `MonoidHom.isRotaBaxterOp`.
- `RotaBaxterGroup.GroupClass`, `RotaBaxterGroup.CommGroupClass`, `RotaBaxterGroup.rbOp`,
  `RotaBaxterGroup.ofGroupClass`, `RotaBaxterGroup.isRotaBaxterOp_rbOp`,
  `RotaBaxterGroup.rbOp_one`, `RotaBaxterGroup.rbOp_mul_rbOp`, `RotaBaxterGroup.rbOp_inv_conj`,
  `RotaBaxterGroup.rangeSubgroup`, `RotaBaxterGroup.rbOp_mul_of_commute`,
  `RotaBaxterGroup.rbOp_mul_of_mul_comm`, `RotaBaxterGroup.rbOpMonoidHom`,
  `RotaBaxterGroup.WithOp`, `RotaBaxterGroup.MultiplicativeOp`.
- `RotaBaxterGroup.Subgroup`, `RotaBaxterGroup.Subgroup.instCompleteLattice`,
  `RotaBaxterGroup.Subgroup.instGroupClassSubtype`, `RotaBaxterGroup.Subgroup.subtype`,
  `RotaBaxterGroup.Subgroup.center`, `RotaBaxterGroup.Hom`, `RotaBaxterGroup.Hom.ker`,
  `RotaBaxterGroup.Hom.range`, `RotaBaxterGroup.Equiv`, `RotaBaxterGroup.Equiv.ofBijective`,
  `RotaBaxterGroup.Aut`, `RotaBaxterGroup.Aut.toMulAut`.
- `Subgroup.IsRotaBaxterInvariant`, `QuotientGroup.instRotaBaxterGroupClass`,
  `QuotientGroup.mkRotaBaxterHom`, `QuotientGroup.liftRotaBaxterHom`,
  `Prod.instRotaBaxterGroupClass`, `Pi.instRotaBaxterGroupClass`,
  `RotaBaxterGroup.exists_mulHom_not_isRotaBaxterOp`.

## References

- L. Guo, *An Introduction to Rota--Baxter Algebra*, Surveys of Modern Mathematics,
  International Press, 2012.
- L. Guo, H. Lang, and Y. Sheng, *Integration and geometrization of Rota--Baxter Lie algebras*,
  Adv. Math. **387** (2021), 107834, `doi:10.1016/j.aim.2021.107834`.
- V. G. Bardakov and V. Gubarev, *Rota--Baxter groups, skew left braces, and the Yang--Baxter
  equation*, J. Algebra **596** (2022), 328--351, `doi:10.1016/j.jalgebra.2021.12.036`.

## Tags

Rota-Baxter group, typeclass, Rota-Baxter subgroup, quotient group
-/

public section

/-! ### 1. Abelian Characterization of `Group.IsRotaBaxterOp` -/

section AbelianIsRotaBaxterOp

variable {G : Type*} [CommGroup G]

/-- On an abelian group, a map `R : G → G` is a Rota–Baxter operator of weight `1` if and only if
it is multiplicative (`R (x * y) = R x * R y` for all `x, y : G`). -/
theorem Group.isRotaBaxterOp_iff_isMulHom {R : G → G} :
    Group.IsRotaBaxterOp R ↔ ∀ x y : G, R (x * y) = R x * R y := by
  refine ⟨fun hR x y ↦ ?_, fun hmul x y ↦ ?_⟩
  · have h := hR x y
    have harg : x * R x * y * (R x)⁻¹ = x * y := by
      rw [mul_assoc x (R x) y, mul_comm (R x) y, ← mul_assoc x y (R x), mul_inv_cancel_right]
    rwa [harg, eq_comm] at h
  · have harg : x * R x * y * (R x)⁻¹ = x * y := by
      rw [mul_assoc x (R x) y, mul_comm (R x) y, ← mul_assoc x y (R x), mul_inv_cancel_right]
    rw [harg, hmul]

/-- Bundle a Rota–Baxter operator of weight `1` on an abelian group as a `MonoidHom`. -/
def Group.IsRotaBaxterOp.toMonoidHom {R : G → G} (hR : Group.IsRotaBaxterOp R) : G →* G where
  toFun := R
  map_one' := hR.map_one
  map_mul' := Group.isRotaBaxterOp_iff_isMulHom.mp hR

lemma Group.IsRotaBaxterOp.toMonoidHom_def {R : G → G} (hR : Group.IsRotaBaxterOp R) :
    ⇑hR.toMonoidHom = R := by
  dsimp only [Group.IsRotaBaxterOp.toMonoidHom]; rfl

@[simp, grind =] lemma Group.IsRotaBaxterOp.toMonoidHom_apply {R : G → G}
    (hR : Group.IsRotaBaxterOp R) (x : G) : hR.toMonoidHom x = R x := by
  dsimp only [Group.IsRotaBaxterOp.toMonoidHom]; rfl

/-- Every group endomorphism of an abelian group is a Rota–Baxter operator of weight `1`. -/
theorem MonoidHom.isRotaBaxterOp (f : G →* G) : Group.IsRotaBaxterOp f :=
  Group.isRotaBaxterOp_iff_isMulHom.mpr f.map_mul

end AbelianIsRotaBaxterOp

/-! ### 2. Typeclasses `RotaBaxterGroup.GroupClass` and Type Wrappers -/

namespace RotaBaxterGroup

/-- Typeclass equipping a group `G` with a distinguished weight-`1` Rota–Baxter operator
`rbOp : G → G` satisfying `rbOp x * rbOp y = rbOp (x * rbOp x * y * (rbOp x)⁻¹)`. -/
class GroupClass (G : Type*) extends Group G where
  /-- The distinguished Rota–Baxter operator of weight `1` on `G`. -/
  rbOp : G → G
  /-- The weight-`1` Rota–Baxter identity. -/
  rbOp_mul_rbOp' (x y : G) : rbOp x * rbOp y = rbOp (x * rbOp x * y * (rbOp x)⁻¹)

/-- Typeclass for a commutative group equipped with a weight-`1` Rota–Baxter operator. -/
class CommGroupClass (G : Type*) extends CommGroup G, GroupClass G

/-- Abbreviations for `RotaBaxterGroup.GroupClass.rbOp`. -/
@[expose] def rbOp {G : Type*} [GroupClass G] : G → G := GroupClass.rbOp

/-- View `[RotaBaxterGroup.GroupClass G]` as a bundled
`PaperLib.RotaBaxter.RotaBaxterGroup G`. -/
def ofGroupClass (G : Type*) [GroupClass G] : PaperLib.RotaBaxter.RotaBaxterGroup G where
  toFun := rbOp
  map_mul_conj' := GroupClass.rbOp_mul_rbOp'

@[simp, grind =] lemma ofGroupClass_apply {G : Type*} [GroupClass G] (x : G) :
    ofGroupClass G x = rbOp x := by
  dsimp only [ofGroupClass]; rfl

section Basic
variable {G : Type*} [GroupClass G]

/-- The distinguished operator `rbOp` satisfies `Group.IsRotaBaxterOp`. -/
theorem isRotaBaxterOp_rbOp : Group.IsRotaBaxterOp (rbOp (G := G)) :=
  GroupClass.rbOp_mul_rbOp'

/-- The defining weight-`1` Rota–Baxter identity for `RotaBaxterGroup.rbOp`. -/
theorem rbOp_mul_rbOp (x y : G) : rbOp x * rbOp y = rbOp (x * rbOp x * y * (rbOp x)⁻¹) :=
  GroupClass.rbOp_mul_rbOp' x y

/-- The Rota–Baxter operator preserves the identity element. -/
@[simp, grind =] theorem rbOp_one : rbOp (1 : G) = 1 :=
  (isRotaBaxterOp_rbOp (G := G)).map_one

/-- Twisted inversion identity `rbOp ((rbOp x)⁻¹ * x⁻¹ * rbOp x) = (rbOp x)⁻¹`. -/
theorem rbOp_inv_conj (x : G) : rbOp ((rbOp x)⁻¹ * x⁻¹ * rbOp x) = (rbOp x)⁻¹ :=
  ((isRotaBaxterOp_rbOp (G := G)).inv_apply_eq x).symm

variable (G) in
/-- The image of `rbOp` as a subgroup of `G`. -/
def rangeSubgroup : _root_.Subgroup G := (isRotaBaxterOp_rbOp (G := G)).rangeSubgroup

lemma rangeSubgroup_def : rangeSubgroup G = (isRotaBaxterOp_rbOp (G := G)).rangeSubgroup := by
  dsimp only [rangeSubgroup]

@[grind =] lemma mem_rangeSubgroup {g : G} :
    g ∈ rangeSubgroup G ↔ g ∈ Set.range (rbOp (G := G)) := by
  dsimp only [rangeSubgroup]; rfl

lemma rbOp_mem_rangeSubgroup (x : G) : rbOp x ∈ rangeSubgroup G := by
  rw [mem_rangeSubgroup]; exact ⟨x, rfl⟩

/-- If `rbOp x` commutes with `y`, then `rbOp (x * y) = rbOp x * rbOp y`. -/
theorem rbOp_mul_of_commute {x y : G} (h : Commute (rbOp x) y) :
    rbOp (x * y) = rbOp x * rbOp y := by
  have h1 := rbOp_mul_rbOp x y
  have harg : x * rbOp x * y * (rbOp x)⁻¹ = x * y := by
    rw [mul_assoc x (rbOp x) y, h.eq, ← mul_assoc x y (rbOp x), mul_inv_cancel_right]
  rwa [harg, eq_comm] at h1

/-- If multiplication on `G` is commutative, then `rbOp` is multiplicative. -/
theorem rbOp_mul_of_mul_comm (hcomm : ∀ a b : G, a * b = b * a) (x y : G) :
    rbOp (x * y) = rbOp x * rbOp y := rbOp_mul_of_commute (hcomm (rbOp x) y)

end Basic

section Comm
variable {G : Type*} [CommGroupClass G]

/-- In a commutative Rota–Baxter group, `rbOp` preserves multiplication. -/
@[simp, grind =] theorem rbOp_mul (x y : G) : rbOp (x * y) = rbOp x * rbOp y :=
  rbOp_mul_of_mul_comm mul_comm x y

/-- In a commutative Rota–Baxter group, `rbOp` preserves inverses. -/
@[simp, grind =] theorem rbOp_inv (x : G) : rbOp x⁻¹ = (rbOp x)⁻¹ := by
  have h := rbOp_inv_conj x
  have harg : (rbOp x)⁻¹ * x⁻¹ * rbOp x = x⁻¹ := by
    rw [mul_comm (rbOp x)⁻¹ x⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  rwa [harg] at h

variable (G) in
/-- The Rota–Baxter operator of a commutative Rota–Baxter group as a group endomorphism. -/
def rbOpMonoidHom : G →* G := (isRotaBaxterOp_rbOp (G := G)).toMonoidHom

lemma rbOpMonoidHom_def : rbOpMonoidHom G = (isRotaBaxterOp_rbOp (G := G)).toMonoidHom := by
  dsimp only [rbOpMonoidHom]

@[simp, grind =] lemma rbOpMonoidHom_apply (x : G) : rbOpMonoidHom G x = rbOp x := by
  rw [rbOpMonoidHom_def, Group.IsRotaBaxterOp.toMonoidHom_apply]

end Comm

/-- Type wrapper equipping a group `G` with a chosen operator `R` satisfying
`Group.IsRotaBaxterOp R`. -/
@[ext] structure WithOp {G : Type*} [Group G] (R : G → G) (hR : Group.IsRotaBaxterOp R) where
  /-- The underlying group element. -/
  val : G

namespace WithOp
section Group
variable {G : Type*} [Group G] {R : G → G} {hR : Group.IsRotaBaxterOp R}

/-- Construct an element of `WithOp R hR` from `G`. -/
@[expose] def ofVal (x : G) : WithOp R hR := ⟨x⟩

lemma ofVal_def (x : G) : (ofVal x : WithOp R hR) = ⟨x⟩ := rfl

@[simp, grind =] lemma val_ofVal (x : G) : (ofVal x : WithOp R hR).val = x := rfl

@[simp, grind =] lemma ofVal_val (x : WithOp R hR) : ofVal x.val = x := rfl

lemma val_injective : Function.Injective (val (R := R) (hR := hR)) :=
  fun _ _ h ↦ WithOp.ext h

lemma ofVal_injective : Function.Injective (ofVal (R := R) (hR := hR)) :=
  fun _ _ h ↦ congrArg val h

/-- Equivalence between `WithOp R hR` and `G`. -/
@[expose] def equiv : WithOp R hR ≃ G := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equiv_apply (x : WithOp R hR) : equiv x = x.val := rfl

@[simp, grind =] lemma equiv_symm_apply (x : G) :
    (equiv (R := R) (hR := hR)).symm x = ofVal x := rfl

/-- Decidable equality transferred from `G` to `WithOp R hR`. -/
instance instDecidableEq [DecidableEq G] : DecidableEq (WithOp R hR) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ⟨WithOp.ext, congrArg val⟩

/-- `Finite` instance transferred from `G` to `WithOp R hR`. -/
instance instFinite [Finite G] : Finite (WithOp R hR) := Finite.of_equiv G equiv.symm

/-- `Fintype` instance transferred from `G` to `WithOp R hR`. -/
instance instFintype [Fintype G] : Fintype (WithOp R hR) := Fintype.ofEquiv G equiv.symm

/-- The `RotaBaxterGroup.GroupClass` structure on `WithOp R hR`. -/
instance instGroupClass : GroupClass (WithOp R hR) where
  mul a b := ⟨a.val * b.val⟩; one := ⟨1⟩; inv a := ⟨a.val⁻¹⟩; div a b := ⟨a.val / b.val⟩
  npow n a := ⟨a.val ^ n⟩; zpow n a := ⟨a.val ^ n⟩
  mul_assoc a b c := WithOp.ext (mul_assoc a.val b.val c.val)
  one_mul a := WithOp.ext (one_mul a.val)
  mul_one a := WithOp.ext (mul_one a.val)
  div_eq_mul_inv a b := WithOp.ext (div_eq_mul_inv a.val b.val)
  inv_mul_cancel a := WithOp.ext (inv_mul_cancel a.val)
  npow_zero a := WithOp.ext (pow_zero a.val)
  npow_succ n a := WithOp.ext (pow_succ a.val n)
  zpow_zero' a := WithOp.ext (zpow_zero a.val)
  zpow_succ' n a := WithOp.ext <| by
    change a.val ^ (n.succ : ℤ) = a.val ^ (n : ℤ) * a.val; rw [Nat.cast_succ, zpow_add_one]
  zpow_neg' n a := WithOp.ext <| by
    change a.val ^ Int.negSucc n = (a.val ^ (n.succ : ℤ))⁻¹; rw [zpow_negSucc, zpow_natCast]
  rbOp a := ⟨R a.val⟩
  rbOp_mul_rbOp' a b := WithOp.ext (hR a.val b.val)

@[simp, grind =] lemma val_one : (1 : WithOp R hR).val = 1 := rfl

@[simp, grind =] lemma val_mul (a b : WithOp R hR) : (a * b).val = a.val * b.val := rfl

@[simp, grind =] lemma val_inv (a : WithOp R hR) : a⁻¹.val = a.val⁻¹ := rfl

@[simp, grind =] lemma val_div (a b : WithOp R hR) : (a / b).val = a.val / b.val := rfl

@[simp, grind =] lemma val_rbOp (a : WithOp R hR) : (rbOp a).val = R a.val := rfl

@[simp, grind =] lemma ofVal_one : (ofVal (1 : G) : WithOp R hR) = 1 := rfl

@[simp, grind =] lemma ofVal_mul (a b : G) :
    (ofVal (a * b) : WithOp R hR) = ofVal a * ofVal b := rfl

@[simp, grind =] lemma ofVal_inv (a : G) : (ofVal a⁻¹ : WithOp R hR) = (ofVal a)⁻¹ := rfl

@[simp, grind =] lemma rbOp_ofVal (a : G) : rbOp (ofVal a : WithOp R hR) = ofVal (R a) := rfl

/-- Multiplicative isomorphism between `WithOp R hR` and `G`. -/
@[expose] def mulEquiv : WithOp R hR ≃* G := ⟨equiv, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma mulEquiv_apply (x : WithOp R hR) : mulEquiv x = x.val := rfl

@[simp, grind =] lemma mulEquiv_symm_apply (x : G) :
    (mulEquiv (R := R) (hR := hR)).symm x = ofVal x := rfl
end Group

section CommGroup
variable {G : Type*} [CommGroup G] {R : G → G} {hR : Group.IsRotaBaxterOp R}
/-- When `G` is commutative, `WithOp R hR` is a `CommGroupClass`. -/
instance instCommGroupClass : CommGroupClass (WithOp R hR) where
  mul_comm a b := WithOp.ext (mul_comm a.val b.val)
end CommGroup
end WithOp

/-- Multiplicative wrapper equipping an additive abelian group `(I, +)` and additive endomorphism
`R_I : I →+ I` with a `CommGroupClass` structure. -/
@[ext] structure MultiplicativeOp {I : Type*} [AddCommGroup I] (R_I : I →+ I) where
  /-- The underlying element of `I`. -/
  toAdd : I

namespace MultiplicativeOp
variable {I : Type*} [AddCommGroup I] {R_I : I →+ I}

/-- Inject an element of `I` into `MultiplicativeOp R_I`. -/
@[expose] def ofAdd (x : I) : MultiplicativeOp R_I := ⟨x⟩

lemma ofAdd_def (x : I) : (ofAdd x : MultiplicativeOp R_I) = ⟨x⟩ := rfl

@[simp, grind =] lemma toAdd_ofAdd (x : I) : (ofAdd x : MultiplicativeOp R_I).toAdd = x := rfl

@[simp, grind =] lemma ofAdd_toAdd (x : MultiplicativeOp R_I) : ofAdd x.toAdd = x := rfl

lemma toAdd_injective : Function.Injective (toAdd (R_I := R_I)) :=
  fun _ _ h ↦ MultiplicativeOp.ext h

lemma ofAdd_injective : Function.Injective (ofAdd (R_I := R_I)) :=
  fun _ _ h ↦ congrArg toAdd h

/-- Underlying bijection `MultiplicativeOp R_I ≃ I`. -/
@[expose] def equiv : MultiplicativeOp R_I ≃ I := ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma equiv_apply (x : MultiplicativeOp R_I) : equiv x = x.toAdd := rfl

@[simp, grind =] lemma equiv_symm_apply (x : I) : (equiv (R_I := R_I)).symm x = ofAdd x := rfl

/-- Decidable equality transferred from `I` to `MultiplicativeOp R_I`. -/
instance instDecidableEq [DecidableEq I] : DecidableEq (MultiplicativeOp R_I) :=
  fun a b ↦ decidable_of_iff (a.toAdd = b.toAdd) ⟨MultiplicativeOp.ext, congrArg toAdd⟩

/-- `Finite` instance transferred from `I` to `MultiplicativeOp R_I`. -/
instance instFinite [Finite I] : Finite (MultiplicativeOp R_I) := Finite.of_equiv I equiv.symm

/-- `Fintype` instance transferred from `I` to `MultiplicativeOp R_I`. -/
instance instFintype [Fintype I] : Fintype (MultiplicativeOp R_I) := Fintype.ofEquiv I equiv.symm

/-- Commutative Rota–Baxter group structure on `MultiplicativeOp R_I`, with `1 = ofAdd 0`,
`ofAdd x * ofAdd y = ofAdd (x + y)`, and `rbOp (ofAdd x) = ofAdd (R_I x)`. -/
instance instCommGroupClass : CommGroupClass (MultiplicativeOp R_I) where
  mul a b := ⟨a.toAdd + b.toAdd⟩; one := ⟨0⟩; inv a := ⟨-a.toAdd⟩; div a b := ⟨a.toAdd - b.toAdd⟩
  npow n a := ⟨n • a.toAdd⟩; zpow n a := ⟨n • a.toAdd⟩
  mul_assoc a b c := MultiplicativeOp.ext (add_assoc a.toAdd b.toAdd c.toAdd)
  one_mul a := MultiplicativeOp.ext (zero_add a.toAdd)
  mul_one a := MultiplicativeOp.ext (add_zero a.toAdd)
  mul_comm a b := MultiplicativeOp.ext (add_comm a.toAdd b.toAdd)
  div_eq_mul_inv a b := MultiplicativeOp.ext (sub_eq_add_neg a.toAdd b.toAdd)
  inv_mul_cancel a := MultiplicativeOp.ext (neg_add_cancel a.toAdd)
  npow_zero a := MultiplicativeOp.ext (zero_nsmul a.toAdd)
  npow_succ n a := MultiplicativeOp.ext (succ_nsmul a.toAdd n)
  zpow_zero' a := MultiplicativeOp.ext (zero_zsmul a.toAdd)
  zpow_succ' n a := MultiplicativeOp.ext <| by
    change (n.succ : ℤ) • a.toAdd = (n : ℤ) • a.toAdd + a.toAdd
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zpow_neg' n a := MultiplicativeOp.ext <| by
    change Int.negSucc n • a.toAdd = -((n.succ : ℤ) • a.toAdd); rw [negSucc_zsmul, natCast_zsmul]
  rbOp a := ⟨R_I a.toAdd⟩
  rbOp_mul_rbOp' a b := MultiplicativeOp.ext <| by
    change R_I a.toAdd + R_I b.toAdd = R_I (a.toAdd + R_I a.toAdd + b.toAdd + -R_I a.toAdd)
    have harg : a.toAdd + R_I a.toAdd + b.toAdd + -R_I a.toAdd = a.toAdd + b.toAdd := by
      rw [add_assoc a.toAdd (R_I a.toAdd) b.toAdd, add_comm (R_I a.toAdd) b.toAdd,
        ← add_assoc a.toAdd b.toAdd (R_I a.toAdd), add_neg_cancel_right]
    rw [harg, map_add]

@[simp, grind =] lemma toAdd_one : (1 : MultiplicativeOp R_I).toAdd = 0 := rfl

@[simp, grind =] lemma toAdd_mul (a b : MultiplicativeOp R_I) :
    (a * b).toAdd = a.toAdd + b.toAdd := rfl

@[simp, grind =] lemma toAdd_inv (a : MultiplicativeOp R_I) : a⁻¹.toAdd = -a.toAdd := rfl

@[simp, grind =] lemma toAdd_div (a b : MultiplicativeOp R_I) :
    (a / b).toAdd = a.toAdd - b.toAdd := rfl

@[simp, grind =] lemma toAdd_rbOp (a : MultiplicativeOp R_I) :
    (rbOp a).toAdd = R_I a.toAdd := rfl

@[simp, grind =] lemma ofAdd_zero : (ofAdd (0 : I) : MultiplicativeOp R_I) = 1 := rfl

@[simp, grind =] lemma ofAdd_add (x y : I) :
    (ofAdd (x + y) : MultiplicativeOp R_I) = ofAdd x * ofAdd y := rfl

@[simp, grind =] lemma ofAdd_neg (x : I) :
    (ofAdd (-x) : MultiplicativeOp R_I) = (ofAdd x)⁻¹ := rfl

@[simp, grind =] lemma rbOp_ofAdd (x : I) :
    rbOp (ofAdd x : MultiplicativeOp R_I) = ofAdd (R_I x) := rfl

/-- Additive isomorphism `Additive (MultiplicativeOp R_I) ≃+ I`. -/
@[expose] def addEquiv : Additive (MultiplicativeOp R_I) ≃+ I :=
  ⟨⟨fun x ↦ (Additive.toMul x).toAdd, fun x ↦ Additive.ofMul (ofAdd x), fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩

@[simp, grind =] lemma addEquiv_apply (x : Additive (MultiplicativeOp R_I)) :
    addEquiv x = (Additive.toMul x).toAdd := rfl

@[simp, grind =] lemma addEquiv_symm_apply (x : I) :
    (addEquiv (R_I := R_I)).symm x = Additive.ofMul (ofAdd x) := rfl

/-- Multiplicative isomorphism `MultiplicativeOp R_I ≃* Multiplicative I`. -/
@[expose] def mulEquivMultiplicative : MultiplicativeOp R_I ≃* Multiplicative I :=
  ⟨⟨fun x ↦ Multiplicative.ofAdd x.toAdd, fun x ↦ ofAdd (Multiplicative.toAdd x),
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma mulEquivMultiplicative_apply (x : MultiplicativeOp R_I) :
    mulEquivMultiplicative x = Multiplicative.ofAdd x.toAdd := rfl

@[simp, grind =] lemma mulEquivMultiplicative_symm_apply (x : Multiplicative I) :
    (mulEquivMultiplicative (R_I := R_I)).symm x = ofAdd (Multiplicative.toAdd x) := rfl
end MultiplicativeOp

/-! ### 3. Rota–Baxter Subgroups -/

/-- A *Rota–Baxter subgroup* of `G` is a subgroup of `G` closed under `RotaBaxterGroup.rbOp`. -/
structure Subgroup (G : Type*) [GroupClass G] extends _root_.Subgroup G where
  /-- Closure of the carrier under `RotaBaxterGroup.rbOp`. -/
  rbOp_mem' {x : G} : x ∈ carrier → rbOp x ∈ carrier

namespace Subgroup
variable {G : Type*} [GroupClass G]

/-- `SetLike` instance on `RotaBaxterGroup.Subgroup G`. -/
instance instSetLike : SetLike (Subgroup G) G where
  coe H := H.carrier
  coe_injective H K h := by cases H; cases K; congr; exact SetLike.coe_injective h

/-- Inclusion partial order on `RotaBaxterGroup.Subgroup G`. -/
instance instPartialOrder : PartialOrder (Subgroup G) := .ofSetLike (Subgroup G)

/-- `SubgroupClass` instance on `RotaBaxterGroup.Subgroup G`. -/
instance instSubgroupClass : SubgroupClass (Subgroup G) G where
  mul_mem {H} := H.mul_mem'; one_mem H := H.one_mem'; inv_mem {H} := H.inv_mem'

@[simp, grind =] lemma mem_toSubgroup {H : Subgroup G} {x : G} : x ∈ H.toSubgroup ↔ x ∈ H :=
  Iff.rfl

@[simp, grind =] lemma mem_mk (H : _root_.Subgroup G)
    (h : ∀ {x : G}, x ∈ H → rbOp x ∈ H) {x : G} :
    x ∈ Subgroup.mk H h ↔ x ∈ H := Iff.rfl

/-- Extensionality for `RotaBaxterGroup.Subgroup G`. -/
@[ext] theorem ext {H K : Subgroup G} (h : ∀ x : G, x ∈ H ↔ x ∈ K) : H = K := SetLike.ext h

/-- A Rota–Baxter subgroup is closed under `rbOp`. -/
lemma rbOp_mem (H : Subgroup G) {x : G} (hx : x ∈ H) : rbOp x ∈ H := H.rbOp_mem' hx

/-- Top Rota–Baxter subgroup `⊤` with carrier `Set.univ`. -/
instance instTop : Top (Subgroup G) where
  top := { (⊤ : _root_.Subgroup G) with rbOp_mem' := fun _ ↦ trivial }

/-- Bottom Rota–Baxter subgroup `⊥` with carrier `{1}`. -/
instance instBot : Bot (Subgroup G) where
  bot := { (⊥ : _root_.Subgroup G) with rbOp_mem' := by rintro _ rfl; exact rbOp_one }

/-- `Inhabited` instance on `RotaBaxterGroup.Subgroup G` via `⊥`. -/
instance instInhabited : Inhabited (Subgroup G) := ⟨⊥⟩

/-- Binary intersection `H ⊓ K` of Rota–Baxter subgroups. -/
instance instMin : Min (Subgroup G) where
  min H K :=
    { H.toSubgroup ⊓ K.toSubgroup with
      rbOp_mem' := fun hx ↦ ⟨H.rbOp_mem hx.1, K.rbOp_mem hx.2⟩ }

/-- Arbitrary intersection `sInf s` of Rota–Baxter subgroups. -/
instance instInfSet : InfSet (Subgroup G) where
  sInf s :=
    { carrier := ⋂ H ∈ s, (H : Set G)
      mul_mem' := fun hx hy ↦ Set.mem_biInter fun H hH ↦
        mul_mem (Set.mem_iInter₂.mp hx H hH) (Set.mem_iInter₂.mp hy H hH)
      one_mem' := Set.mem_biInter fun H _ ↦ one_mem H
      inv_mem' := fun hx ↦ Set.mem_biInter fun H hH ↦ inv_mem (Set.mem_iInter₂.mp hx H hH)
      rbOp_mem' := fun hx ↦ Set.mem_biInter fun H hH ↦ H.rbOp_mem (Set.mem_iInter₂.mp hx H hH) }

@[simp] lemma mem_top (x : G) : x ∈ (⊤ : Subgroup G) := trivial

@[simp, norm_cast] lemma coe_top : ((⊤ : Subgroup G) : Set G) = Set.univ := rfl

@[simp, grind =] lemma mem_bot {x : G} : x ∈ (⊥ : Subgroup G) ↔ x = 1 := Iff.rfl

@[simp, norm_cast] lemma coe_bot : ((⊥ : Subgroup G) : Set G) = {1} := rfl

@[simp, grind =] lemma mem_inf {H K : Subgroup G} {x : G} : x ∈ H ⊓ K ↔ x ∈ H ∧ x ∈ K := Iff.rfl

@[simp, norm_cast] lemma coe_inf (H K : Subgroup G) :
    ((H ⊓ K : Subgroup G) : Set G) = (H : Set G) ∩ K := rfl

@[simp, grind =] lemma mem_sInf {s : Set (Subgroup G)} {x : G} :
    x ∈ sInf s ↔ ∀ H ∈ s, x ∈ H := Set.mem_iInter₂

@[simp, norm_cast] lemma coe_sInf (s : Set (Subgroup G)) :
    ((sInf s : Subgroup G) : Set G) = ⋂ H ∈ s, (H : Set G) := rfl

/-- Complete lattice structure on `RotaBaxterGroup.Subgroup G` ordered by inclusion. -/
instance instCompleteLattice : CompleteLattice (Subgroup G) :=
  { completeLatticeOfInf (Subgroup G) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    bot := ⊥, bot_le := fun H _ hx ↦ (mem_bot.mp hx).symm ▸ one_mem H
    top := ⊤, le_top := fun _ _ _ ↦ trivial
    inf := (· ⊓ ·), le_inf := fun _ _ _ ha hb _ hx ↦ ⟨ha hx, hb hx⟩
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right }

/-- Every Rota–Baxter subgroup inherits a `GroupClass` structure on its subtype. -/
instance instGroupClassSubtype (H : Subgroup G) : GroupClass H where
  toGroup := H.toSubgroup.toGroup
  rbOp x := ⟨rbOp x.1, H.rbOp_mem x.2⟩
  rbOp_mul_rbOp' x y := Subtype.ext (rbOp_mul_rbOp x.1 y.1)

@[simp, grind =] lemma coe_rbOp_subtype (H : Subgroup G) (x : H) :
    ((rbOp x : H) : G) = rbOp (x : G) := rfl

/-- The center `_root_.Subgroup.center G` as a `RotaBaxterGroup.Subgroup G`, provided it is
preserved by `rbOp`. -/
def center (hZ : ∀ z ∈ _root_.Subgroup.center G, rbOp z ∈ _root_.Subgroup.center G) :
    Subgroup G := ⟨_root_.Subgroup.center G, fun hz ↦ hZ _ hz⟩

lemma toSubgroup_center
    (hZ : ∀ z ∈ _root_.Subgroup.center G, rbOp z ∈ _root_.Subgroup.center G) :
    (center hZ).toSubgroup = _root_.Subgroup.center G := by
  dsimp only [center]

@[simp, grind =] lemma mem_center
    (hZ : ∀ z ∈ _root_.Subgroup.center G, rbOp z ∈ _root_.Subgroup.center G) {x : G} :
    x ∈ center hZ ↔ x ∈ _root_.Subgroup.center G := by
  dsimp only [center]; rfl

end Subgroup

/-! ### 4. Morphisms, Isomorphisms, and Automorphisms -/

/-- A *Rota–Baxter group homomorphism* is a group homomorphism `G₁ →* G₂` commuting with `rbOp`. -/
structure Hom (G₁ G₂ : Type*) [GroupClass G₁] [GroupClass G₂] extends G₁ →* G₂ where
  /-- Commutation with the Rota–Baxter operators. -/
  map_rbOp' (x : G₁) : toFun (rbOp x) = rbOp (toFun x)

namespace Hom
variable {G₁ G₂ G₃ G₄ : Type*} [GroupClass G₁] [GroupClass G₂] [GroupClass G₃] [GroupClass G₄]

/-- `FunLike` instance on `RotaBaxterGroup.Hom G₁ G₂`. -/
instance instFunLike : FunLike (Hom G₁ G₂) G₁ G₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `MonoidHomClass` instance on `RotaBaxterGroup.Hom G₁ G₂`. -/
instance instMonoidHomClass : MonoidHomClass (Hom G₁ G₂) G₁ G₂ where
  map_mul f := f.map_mul'; map_one f := f.map_one'

@[simp, grind =] lemma coe_toMonoidHom (f : Hom G₁ G₂) : ⇑f.toMonoidHom = f := rfl

@[simp, grind =] lemma mk_apply (f : G₁ →* G₂)
    (h : ∀ x : G₁, f (rbOp x) = rbOp (f x)) (x : G₁) : (Hom.mk f h) x = f x := rfl

@[simp] lemma toMonoidHom_mk (f : G₁ →* G₂) (h : ∀ x : G₁, f (rbOp x) = rbOp (f x)) :
    (Hom.mk f h).toMonoidHom = f := rfl

/-- Extensionality for `RotaBaxterGroup.Hom G₁ G₂`. -/
@[ext] theorem ext {f g : Hom G₁ G₂} (h : ∀ x : G₁, f x = g x) : f = g := DFunLike.ext f g h

/-- A Rota–Baxter group homomorphism commutes with `rbOp`. -/
@[simp, grind =] lemma map_rbOp (f : Hom G₁ G₂) (x : G₁) : f (rbOp x) = rbOp (f x) := f.map_rbOp' x

variable (G₁) in
/-- Identity morphism of a Rota–Baxter group. -/
@[expose] def id : Hom G₁ G₁ := ⟨MonoidHom.id G₁, fun _ ↦ rfl⟩

@[simp, grind =] lemma id_apply (x : G₁) : Hom.id G₁ x = x := rfl

/-- Composition of Rota–Baxter group homomorphisms. -/
@[expose] def comp (g : Hom G₂ G₃) (f : Hom G₁ G₂) : Hom G₁ G₃ where
  toMonoidHom := g.toMonoidHom.comp f.toMonoidHom
  map_rbOp' x := by simp only [MonoidHom.toFun_eq_coe, MonoidHom.comp_apply, coe_toMonoidHom,
    map_rbOp]

@[simp, grind =] lemma comp_apply (g : Hom G₂ G₃) (f : Hom G₁ G₂) (x : G₁) :
    g.comp f x = g (f x) := rfl

@[simp] lemma comp_id (f : Hom G₁ G₂) : f.comp (id G₁) = f := by ext; rfl

@[simp] lemma id_comp (f : Hom G₁ G₂) : (id G₂).comp f = f := by ext; rfl

/-- Associativity of composition of Rota–Baxter group homomorphisms. -/
lemma comp_assoc (h : Hom G₃ G₄) (g : Hom G₂ G₃) (f : Hom G₁ G₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Kernel of a Rota–Baxter group homomorphism as a `RotaBaxterGroup.Subgroup`. -/
def ker (f : Hom G₁ G₂) : Subgroup G₁ where
  toSubgroup := f.toMonoidHom.ker
  rbOp_mem' {x} hx := by
    change f (rbOp x) = 1
    rw [f.map_rbOp, show f x = 1 from hx, rbOp_one]

lemma toSubgroup_ker (f : Hom G₁ G₂) : f.ker.toSubgroup = f.toMonoidHom.ker := by
  dsimp only [ker]

@[simp, grind =] lemma mem_ker (f : Hom G₁ G₂) {x : G₁} : x ∈ f.ker ↔ f x = 1 := by
  dsimp only [ker]; rfl

/-- Range of a Rota–Baxter group homomorphism as a `RotaBaxterGroup.Subgroup`. -/
def range (f : Hom G₁ G₂) : Subgroup G₂ where
  toSubgroup := f.toMonoidHom.range
  rbOp_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨rbOp x, f.map_rbOp x⟩

lemma toSubgroup_range (f : Hom G₁ G₂) : f.range.toSubgroup = f.toMonoidHom.range := by
  dsimp only [range]

@[grind =] lemma mem_range (f : Hom G₁ G₂) {y : G₂} : y ∈ f.range ↔ ∃ x : G₁, f x = y := by
  dsimp only [range]; rfl
end Hom

namespace Subgroup
variable {G : Type*} [GroupClass G]
/-- Canonical inclusion `H → G` of a Rota–Baxter subgroup as a `RotaBaxterGroup.Hom`. -/
@[expose] def subtype (H : Subgroup G) : Hom H G := ⟨H.toSubgroup.subtype, fun _ ↦ rfl⟩

@[simp, grind =] lemma subtype_apply (H : Subgroup G) (x : H) : H.subtype x = x.1 := rfl

/-- The inclusion `H.subtype` is injective. -/
lemma subtype_injective (H : Subgroup G) : Function.Injective H.subtype := Subtype.val_injective
end Subgroup

/-- A *Rota–Baxter group isomorphism* is a group isomorphism `G₁ ≃* G₂` commuting with `rbOp`. -/
structure Equiv (G₁ G₂ : Type*) [GroupClass G₁] [GroupClass G₂] extends G₁ ≃* G₂ where
  /-- Commutation with the Rota–Baxter operators. -/
  map_rbOp' (x : G₁) : toFun (rbOp x) = rbOp (toFun x)

namespace Equiv
variable {G₁ G₂ G₃ : Type*} [GroupClass G₁] [GroupClass G₂] [GroupClass G₃]

/-- `EquivLike` instance on `RotaBaxterGroup.Equiv G₁ G₂`. -/
instance instEquivLike : EquivLike (Equiv G₁ G₂) G₁ G₂ where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- `MulEquivClass` instance on `RotaBaxterGroup.Equiv G₁ G₂`. -/
instance instMulEquivClass : MulEquivClass (Equiv G₁ G₂) G₁ G₂ where
  map_mul e := e.map_mul'

@[simp, grind =] lemma coe_toMulEquiv (e : Equiv G₁ G₂) : ⇑e.toMulEquiv = e := rfl

/-- Extensionality for `RotaBaxterGroup.Equiv G₁ G₂`. -/
@[ext] theorem ext {e₁ e₂ : Equiv G₁ G₂} (h : ∀ x : G₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- A Rota–Baxter group isomorphism commutes with `rbOp`. -/
@[simp, grind =] lemma map_rbOp (e : Equiv G₁ G₂) (x : G₁) : e (rbOp x) = rbOp (e x) :=
  e.map_rbOp' x

/-- Underlying `RotaBaxterGroup.Hom` of a `RotaBaxterGroup.Equiv`. -/
@[expose] def toHom (e : Equiv G₁ G₂) : Hom G₁ G₂ := ⟨e.toMulEquiv.toMonoidHom, e.map_rbOp'⟩

@[simp, grind =] lemma toHom_apply (e : Equiv G₁ G₂) (x : G₁) : e.toHom x = e x := rfl

variable (G₁) in
/-- Identity isomorphism of a Rota–Baxter group. -/
@[expose] def refl : Equiv G₁ G₁ := ⟨MulEquiv.refl G₁, fun _ ↦ rfl⟩

@[simp, grind =] lemma refl_apply (x : G₁) : refl G₁ x = x := rfl

/-- Inverse of a Rota–Baxter group isomorphism. -/
@[expose] def symm (e : Equiv G₁ G₂) : Equiv G₂ G₁ where
  toMulEquiv := e.toMulEquiv.symm
  map_rbOp' y := e.toMulEquiv.injective <| by
    have h1 : e (e.toMulEquiv.symm (rbOp y)) = rbOp y := e.toMulEquiv.apply_symm_apply _
    have h2 : e (e.toMulEquiv.symm y) = y := e.toMulEquiv.apply_symm_apply y
    change e (e.toMulEquiv.symm (rbOp y)) = e (rbOp (e.toMulEquiv.symm y))
    rw [h1, e.map_rbOp, h2]

@[simp, grind =] lemma symm_apply_apply (e : Equiv G₁ G₂) (x : G₁) :
    e.symm (e x) = x := e.toMulEquiv.symm_apply_apply x

@[simp, grind =] lemma apply_symm_apply (e : Equiv G₁ G₂) (y : G₂) :
    e (e.symm y) = y := e.toMulEquiv.apply_symm_apply y

@[simp] lemma symm_symm (e : Equiv G₁ G₂) : e.symm.symm = e := by ext; rfl

/-- Composition of Rota–Baxter group isomorphisms. -/
@[expose] def trans (e₁ : Equiv G₁ G₂) (e₂ : Equiv G₂ G₃) : Equiv G₁ G₃ where
  toMulEquiv := e₁.toMulEquiv.trans e₂.toMulEquiv
  map_rbOp' x := by change e₂ (e₁ (rbOp x)) = rbOp (e₂ (e₁ x)); rw [e₁.map_rbOp, e₂.map_rbOp]

@[simp, grind =] lemma trans_apply (e₁ : Equiv G₁ G₂) (e₂ : Equiv G₂ G₃) (x : G₁) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp] lemma self_trans_symm (e : Equiv G₁ G₂) : e.trans e.symm = refl G₁ := ext e.symm_apply_apply

@[simp] lemma symm_trans_self (e : Equiv G₁ G₂) : e.symm.trans e = refl G₂ := ext e.apply_symm_apply

/-- Promote a bijective `RotaBaxterGroup.Hom` to a `RotaBaxterGroup.Equiv`. -/
noncomputable def ofBijective (f : Hom G₁ G₂) (hf : Function.Bijective f) : Equiv G₁ G₂ :=
  ⟨MulEquiv.ofBijective f.toMonoidHom hf, f.map_rbOp'⟩

@[simp, grind =] lemma ofBijective_apply (f : Hom G₁ G₂) (hf : Function.Bijective f) (x : G₁) :
    ofBijective f hf x = f x := by
  dsimp only [ofBijective]; rfl
end Equiv

/-- The group of automorphisms of a Rota–Baxter group `G`. -/
abbrev Aut (G : Type*) [GroupClass G] := Equiv G G

namespace Aut
variable {G : Type*} [GroupClass G]

/-- Group structure on `RotaBaxterGroup.Aut G` with `(φ * ψ) x = φ (ψ x)`, matching `MulAut G`. -/
instance instGroup : Group (Aut G) where
  one := Equiv.refl G; mul φ ψ := ψ.trans φ; inv := Equiv.symm
  mul_assoc _ _ _ := rfl; one_mul _ := rfl; mul_one _ := rfl
  inv_mul_cancel := Equiv.self_trans_symm

/-- `Inhabited` instance on `RotaBaxterGroup.Aut G`. -/
instance instInhabited : Inhabited (Aut G) := ⟨1⟩

lemma one_def : (1 : Aut G) = Equiv.refl G := rfl

lemma mul_def (φ ψ : Aut G) : φ * ψ = ψ.trans φ := rfl

lemma inv_def (φ : Aut G) : φ⁻¹ = φ.symm := rfl

@[simp, grind =] lemma one_apply (x : G) : (1 : Aut G) x = x := rfl

@[simp, grind =] lemma mul_apply (φ ψ : Aut G) (x : G) : (φ * ψ) x = φ (ψ x) := rfl

@[simp, grind =] lemma inv_apply (φ : Aut G) (x : G) : φ⁻¹ x = φ.symm x := rfl

lemma symm_eq_inv (φ : Aut G) : φ.symm = φ⁻¹ := rfl

variable (G) in
/-- Forgetful group homomorphism `RotaBaxterGroup.Aut G →* MulAut G`. -/
@[expose] def toMulAut : Aut G →* MulAut G := ⟨⟨fun φ ↦ φ.toMulEquiv, rfl⟩, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma toMulAut_apply (φ : Aut G) (x : G) : toMulAut G φ x = φ x := rfl

/-- The forgetful homomorphism `RotaBaxterGroup.Aut.toMulAut` is injective. -/
theorem toMulAut_injective : Function.Injective (toMulAut G) :=
  fun _ _ h ↦ Equiv.ext fun x ↦ DFunLike.congr_fun h x
end Aut

end RotaBaxterGroup

/-! ### 5. Normal Invariant Subgroups and Quotient Rota–Baxter Groups -/

/-- A subgroup `N` of a Rota–Baxter group `G` is *Rota–Baxter invariant* if `rbOp x ∈ N` whenever
`x ∈ N`. -/
class Subgroup.IsRotaBaxterInvariant {G : Type*} [RotaBaxterGroup.GroupClass G]
    (N : Subgroup G) : Prop where
  /-- Closure of `N` under `RotaBaxterGroup.rbOp`. -/
  rbOp_mem {x : G} : x ∈ N → RotaBaxterGroup.rbOp x ∈ N

@[grind =] lemma Subgroup.isRotaBaxterInvariant_iff {G : Type*}
    [RotaBaxterGroup.GroupClass G] (N : Subgroup G) :
    N.IsRotaBaxterInvariant ↔ ∀ {x : G}, x ∈ N → RotaBaxterGroup.rbOp x ∈ N :=
  ⟨fun h ↦ h.rbOp_mem, fun h ↦ ⟨h⟩⟩

/-- The underlying subgroup of a `RotaBaxterGroup.Subgroup` is Rota–Baxter invariant. -/
instance RotaBaxterGroup.Subgroup.instIsRotaBaxterInvariant {G : Type*}
    [RotaBaxterGroup.GroupClass G] (H : RotaBaxterGroup.Subgroup G) :
    H.toSubgroup.IsRotaBaxterInvariant where
  rbOp_mem hx := H.rbOp_mem hx

/-- Bundle a Rota–Baxter invariant subgroup as a `RotaBaxterGroup.Subgroup`. -/
def Subgroup.toRotaBaxterSubgroup {G : Type*} [RotaBaxterGroup.GroupClass G] (N : Subgroup G)
    [N.IsRotaBaxterInvariant] : RotaBaxterGroup.Subgroup G :=
  ⟨N, Subgroup.IsRotaBaxterInvariant.rbOp_mem⟩

@[simp, grind =] lemma Subgroup.mem_toRotaBaxterSubgroup {G : Type*}
    [RotaBaxterGroup.GroupClass G] (N : Subgroup G) [N.IsRotaBaxterInvariant] {x : G} :
    x ∈ N.toRotaBaxterSubgroup ↔ x ∈ N := by
  dsimp only [Subgroup.toRotaBaxterSubgroup]; rfl

namespace QuotientGroup
variable {G : Type*} [RotaBaxterGroup.GroupClass G] (N : Subgroup G) [nN : N.Normal]
  [N.IsRotaBaxterInvariant]

/-- Well-definedness of `RotaBaxterGroup.rbOp` on cosets of a normal Rota–Baxter invariant
subgroup `N`. -/
theorem rbOp_rel_of_rel {x y : G}
    (hxy : QuotientGroup.mk (s := N) x = QuotientGroup.mk (s := N) y) :
    QuotientGroup.mk (s := N) (RotaBaxterGroup.rbOp x) =
      QuotientGroup.mk (s := N) (RotaBaxterGroup.rbOp y) := by
  rw [QuotientGroup.eq] at hxy ⊢
  set n : G := x⁻¹ * y with hn_def
  have hy : y = x * n := by rw [hn_def, mul_inv_cancel_left]
  set m : G := (RotaBaxterGroup.rbOp x)⁻¹ * n * RotaBaxterGroup.rbOp x with hm_def
  have hm : m ∈ N := by simpa [hm_def, mul_assoc] using nN.conj_mem n hxy (RotaBaxterGroup.rbOp x)⁻¹
  have hrb_m : RotaBaxterGroup.rbOp m ∈ N := Subgroup.IsRotaBaxterInvariant.rbOp_mem hm
  have hmul := RotaBaxterGroup.rbOp_mul_rbOp x m
  have harg : x * RotaBaxterGroup.rbOp x * m * (RotaBaxterGroup.rbOp x)⁻¹ = y := by
    rw [hm_def, hy]; simp [mul_assoc]
  rw [harg] at hmul
  have heq : (RotaBaxterGroup.rbOp x)⁻¹ * RotaBaxterGroup.rbOp y = RotaBaxterGroup.rbOp m := by
    rw [← hmul, inv_mul_cancel_left]
  rwa [heq]

/-- Induced `RotaBaxterGroup.GroupClass` structure on `G ⧸ N` by a normal Rota–Baxter invariant
subgroup `N`. -/
instance instRotaBaxterGroupClass : RotaBaxterGroup.GroupClass (G ⧸ N) where
  toGroup := QuotientGroup.Quotient.group N
  rbOp := Quotient.lift (fun x : G ↦ QuotientGroup.mk (s := N) (RotaBaxterGroup.rbOp x))
    fun _ _ h ↦ rbOp_rel_of_rel N (QuotientGroup.eq.mpr (QuotientGroup.leftRel_apply.mp h))
  rbOp_mul_rbOp' q₁ q₂ := Quotient.inductionOn₂' q₁ q₂ fun x y ↦ by
    change QuotientGroup.mk (s := N) (RotaBaxterGroup.rbOp x * RotaBaxterGroup.rbOp y) =
      QuotientGroup.mk (s := N)
        (RotaBaxterGroup.rbOp (x * RotaBaxterGroup.rbOp x * y * (RotaBaxterGroup.rbOp x)⁻¹))
    rw [RotaBaxterGroup.rbOp_mul_rbOp]

@[simp] lemma rbOp_mk (x : G) :
    RotaBaxterGroup.rbOp (QuotientGroup.mk (s := N) x) =
      QuotientGroup.mk (s := N) (RotaBaxterGroup.rbOp x) := rfl

/-- Canonical quotient morphism `G → G ⧸ N` as a `RotaBaxterGroup.Hom`. -/
@[expose] def mkRotaBaxterHom : RotaBaxterGroup.Hom G (G ⧸ N) :=
  ⟨QuotientGroup.mk' N, fun _ ↦ rfl⟩

@[simp, grind =] lemma mkRotaBaxterHom_apply (x : G) :
    mkRotaBaxterHom N x = QuotientGroup.mk (s := N) x := rfl

lemma mkRotaBaxterHom_surjective : Function.Surjective (mkRotaBaxterHom N) :=
  QuotientGroup.mk'_surjective N

@[simp] lemma ker_mkRotaBaxterHom : (mkRotaBaxterHom N).ker = N.toRotaBaxterSubgroup := by
  ext x
  rw [RotaBaxterGroup.Hom.mem_ker, Subgroup.mem_toRotaBaxterSubgroup, mkRotaBaxterHom_apply,
    QuotientGroup.eq_one_iff]

/-- Universal factorization of a Rota–Baxter group homomorphism vanishing on `N` through
`G ⧸ N`. -/
def liftRotaBaxterHom {H : Type*} [RotaBaxterGroup.GroupClass H] (f : RotaBaxterGroup.Hom G H)
    (hf : ∀ x ∈ N, f x = 1) : RotaBaxterGroup.Hom (G ⧸ N) H where
  toMonoidHom := QuotientGroup.lift N f.toMonoidHom hf
  map_rbOp' q := Quotient.inductionOn' q fun x ↦ f.map_rbOp x

@[simp, grind =] lemma liftRotaBaxterHom_mk {H : Type*} [RotaBaxterGroup.GroupClass H]
    (f : RotaBaxterGroup.Hom G H) (hf : ∀ x ∈ N, f x = 1) (x : G) :
    liftRotaBaxterHom N f hf (QuotientGroup.mk (s := N) x) = f x := by
  dsimp only [liftRotaBaxterHom]; rfl

@[simp] lemma liftRotaBaxterHom_comp_mkRotaBaxterHom {H : Type*} [RotaBaxterGroup.GroupClass H]
    (f : RotaBaxterGroup.Hom G H) (hf : ∀ x ∈ N, f x = 1) :
    (liftRotaBaxterHom N f hf).comp (mkRotaBaxterHom N) = f := by ext; rfl

/-- Uniqueness of the universal factorization through `G ⧸ N`. -/
theorem liftRotaBaxterHom_unique {H : Type*} [RotaBaxterGroup.GroupClass H]
    (f : RotaBaxterGroup.Hom G H) (hf : ∀ x ∈ N, f x = 1) (g : RotaBaxterGroup.Hom (G ⧸ N) H)
    (hg : g.comp (mkRotaBaxterHom N) = f) : g = liftRotaBaxterHom N f hf := by
  ext q; refine Quotient.inductionOn' q fun x ↦ ?_
  simpa [RotaBaxterGroup.Hom.comp_apply, mkRotaBaxterHom_apply] using DFunLike.congr_fun hg x

end QuotientGroup

/-! ### 6. Direct Products and Indexed Products -/

namespace Prod
variable {G₁ G₂ : Type*} [RotaBaxterGroup.GroupClass G₁] [RotaBaxterGroup.GroupClass G₂]

/-- Coordinatewise `RotaBaxterGroup.GroupClass` structure on `G₁ × G₂`. -/
instance instRotaBaxterGroupClass : RotaBaxterGroup.GroupClass (G₁ × G₂) where
  toGroup := inferInstance
  rbOp p := (RotaBaxterGroup.rbOp p.1, RotaBaxterGroup.rbOp p.2)
  rbOp_mul_rbOp' p q := Prod.ext
    (RotaBaxterGroup.rbOp_mul_rbOp p.1 q.1) (RotaBaxterGroup.rbOp_mul_rbOp p.2 q.2)

@[simp, grind =] lemma fst_rbOp (p : G₁ × G₂) :
    (RotaBaxterGroup.rbOp p).1 = RotaBaxterGroup.rbOp p.1 := rfl

@[simp, grind =] lemma snd_rbOp (p : G₁ × G₂) :
    (RotaBaxterGroup.rbOp p).2 = RotaBaxterGroup.rbOp p.2 := rfl

@[simp, grind =] lemma rbOp_mk (x : G₁) (y : G₂) :
    RotaBaxterGroup.rbOp (x, y) = (RotaBaxterGroup.rbOp x, RotaBaxterGroup.rbOp y) := rfl
end Prod

namespace RotaBaxterGroup.Hom
variable {G₁ G₂ G₃ : Type*} [GroupClass G₁] [GroupClass G₂] [GroupClass G₃]

variable (G₁ G₂) in
/-- First projection `G₁ × G₂ → G₁` as a `RotaBaxterGroup.Hom`. -/
@[expose] def fst : Hom (G₁ × G₂) G₁ := ⟨MonoidHom.fst G₁ G₂, fun _ ↦ rfl⟩

variable (G₁ G₂) in
/-- Second projection `G₁ × G₂ → G₂` as a `RotaBaxterGroup.Hom`. -/
@[expose] def snd : Hom (G₁ × G₂) G₂ := ⟨MonoidHom.snd G₁ G₂, fun _ ↦ rfl⟩

variable (G₁ G₂) in
/-- Left injection `x ↦ (x, 1)` into `G₁ × G₂` as a `RotaBaxterGroup.Hom`. -/
@[expose] def inl : Hom G₁ (G₁ × G₂) := ⟨MonoidHom.inl G₁ G₂, fun _ ↦ Prod.ext rfl rbOp_one.symm⟩

variable (G₁ G₂) in
/-- Right injection `y ↦ (1, y)` into `G₁ × G₂` as a `RotaBaxterGroup.Hom`. -/
@[expose] def inr : Hom G₂ (G₁ × G₂) := ⟨MonoidHom.inr G₁ G₂, fun _ ↦ Prod.ext rbOp_one.symm rfl⟩

/-- Universal pairing `x ↦ (f x, g x)` into `G₁ × G₂` as a `RotaBaxterGroup.Hom`. -/
@[expose] def prod (f : Hom G₃ G₁) (g : Hom G₃ G₂) : Hom G₃ (G₁ × G₂) :=
  ⟨f.toMonoidHom.prod g.toMonoidHom, fun x ↦ Prod.ext (f.map_rbOp x) (g.map_rbOp x)⟩

@[simp, grind =] lemma fst_apply (p : G₁ × G₂) : fst G₁ G₂ p = p.1 := rfl

@[simp, grind =] lemma snd_apply (p : G₁ × G₂) : snd G₁ G₂ p = p.2 := rfl

@[simp, grind =] lemma inl_apply (x : G₁) : inl G₁ G₂ x = (x, 1) := rfl

@[simp, grind =] lemma inr_apply (y : G₂) : inr G₁ G₂ y = (1, y) := rfl

@[simp, grind =] lemma prod_apply (f : Hom G₃ G₁) (g : Hom G₃ G₂) (x : G₃) :
    prod f g x = (f x, g x) := rfl

@[simp] lemma fst_comp_prod (f : Hom G₃ G₁) (g : Hom G₃ G₂) : (fst G₁ G₂).comp (prod f g) = f := by
  ext; rfl

@[simp] lemma snd_comp_prod (f : Hom G₃ G₁) (g : Hom G₃ G₂) : (snd G₁ G₂).comp (prod f g) = g := by
  ext; rfl

@[simp] lemma prod_comp_fst_snd (h : Hom G₃ (G₁ × G₂)) :
    prod ((fst G₁ G₂).comp h) ((snd G₁ G₂).comp h) = h := ext fun _ ↦ rfl

/-- Uniqueness of the universal pairing `RotaBaxterGroup.Hom.prod`. -/
theorem prod_unique {f : Hom G₃ G₁} {g : Hom G₃ G₂} {h : Hom G₃ (G₁ × G₂)}
    (hf : (fst G₁ G₂).comp h = f) (hg : (snd G₁ G₂).comp h = g) : h = prod f g := by
  rw [← hf, ← hg, prod_comp_fst_snd]
end RotaBaxterGroup.Hom

namespace Pi
variable {ι : Type*} {G : ι → Type*} [∀ i, RotaBaxterGroup.GroupClass (G i)]

/-- Coordinatewise `RotaBaxterGroup.GroupClass` structure on `∀ i, G i`. -/
instance instRotaBaxterGroupClass : RotaBaxterGroup.GroupClass (∀ i, G i) where
  toGroup := inferInstance
  rbOp f i := RotaBaxterGroup.rbOp (f i)
  rbOp_mul_rbOp' f g := funext fun i ↦ RotaBaxterGroup.rbOp_mul_rbOp (f i) (g i)

@[simp, grind =] lemma rbOp_apply (f : ∀ i, G i) (i : ι) :
    RotaBaxterGroup.rbOp f i = RotaBaxterGroup.rbOp (f i) := rfl
end Pi

namespace RotaBaxterGroup

/-- There exists a group endomorphism of `Equiv.Perm (Fin 3)` that is not a Rota–Baxter operator
of weight `1`, separating non-abelian Rota–Baxter operators from group endomorphisms. -/
theorem exists_mulHom_not_isRotaBaxterOp :
    ∃ f : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3), ¬ Group.IsRotaBaxterOp f :=
  ⟨MonoidHom.id (Equiv.Perm (Fin 3)), Group.not_isRotaBaxterOp_id_perm_fin3⟩

end RotaBaxterGroup

end
