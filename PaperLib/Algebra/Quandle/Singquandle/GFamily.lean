module

public import PaperLib.Algebra.Quandle.Constructions

import Mathlib.GroupTheory.Perm.Fin

/-!
# $G$-Families of Quandles, Cyclic-Type Quandles, and Associated Quandles

This module develops the algebraic theory of right-acting $G$-families of quandles introduced by
Ishii, Iwakiri, Jang, and Oshiro (*A $G$-family of quandles and handlebody-knots*, Illinois J. Math.
57 (2013), 817–838) under standard Lean axioms:

- Raw axioms (`PaperLib.GFamilyQuandle.IsGFamilyQuandle`), decidability on finite carriers,
  automatic derivation of the identity-action axiom from injectivity and the composition law
  (`PaperLib.GFamilyQuandle.act_one_of_injective`,
  `PaperLib.GFamilyQuandle.act_one_idem_of_act_mul`,
  `PaperLib.GFamilyQuandle.act_one_of_mul_injective`), and the bundled typeclass
  `PaperLib.GFamilyQuandle`.
- Permutation actions (`PaperLib.GFamilyQuandle.actEquiv`), fiber quandles
  (`PaperLib.GFamilyQuandle.FiberQuandle`), and involutoriness of fibers over group elements of
  exponent two (`PaperLib.GFamilyQuandle.isInvolutory_fiberQuandle_of_sq_eq_one`,
  `PaperLib.GFamilyQuandle.isInvolutory_fiberQuandle_zmod2`).
- Bundled homomorphisms (`PaperLib.GFamilyQuandleHom`), equivalences
  (`PaperLib.GFamilyQuandleEquiv`), and pullback along group homomorphisms
  (`PaperLib.GFamilyQuandle.isGFamilyQuandle_comap`, `PaperLib.GFamilyQuandle.Comap`).
- Standard families: trivial $G$-families (`PaperLib.GFamilyQuandle.Trivial`),
  $\mathbb{Z}/2\mathbb{Z}$-families from involutory quandles
  (`PaperLib.GFamilyQuandle.isGFamilyQuandle_zmod2_of_isInvolutory`), Tamaru's cyclic-type
  quandles (`PaperLib.Rack.IsCyclicType`, `PaperLib.Quandle.CyclicType`) inducing $\mathbb{Z}$- and
  $\mathbb{Z}/(n-1)\mathbb{Z}$-families (`PaperLib.GFamilyQuandle.CyclicIntGFamily`,
  `PaperLib.GFamilyQuandle.CyclicZModGFamily`,
  `PaperLib.GFamilyQuandle.isGFamilyQuandle_zmod_of_iterate_act_eq`), and the associated quandle on
  $G \times X$ (`PaperLib.GFamilyQuandle.AssociatedQuandle`) together with finite `[Nontrivial]`
  witnesses.

## Main definitions

- `PaperLib.GFamilyQuandle.IsGFamilyQuandle`, `PaperLib.GFamilyQuandle`,
  `PaperLib.GFamilyQuandle.instDecidableIsGFamilyQuandle`, `PaperLib.GFamilyQuandle.actEquiv`,
  `PaperLib.GFamilyQuandle.FiberQuandle`: axioms, bundled typeclass, decidability, action
  permutations, and fiber quandles.
- `PaperLib.GFamilyQuandleHom`, `PaperLib.GFamilyQuandleEquiv`, `PaperLib.GFamilyQuandle.Comap`:
  morphisms, isomorphisms, and pullback wrapper along group homomorphisms.
- `PaperLib.GFamilyQuandle.Trivial`, `PaperLib.Rack.IsCyclicType`, `PaperLib.Quandle.CyclicType`,
  `PaperLib.Quandle.instCyclicTypeDihedralThree`, `PaperLib.GFamilyQuandle.CyclicIntGFamily`,
  `PaperLib.GFamilyQuandle.CyclicZModGFamily`, `PaperLib.GFamilyQuandle.AssociatedQuandle`:
  standard $G$-family constructions, cyclic-type quandles, and associated quandle on $G \times X$.

## Main results

- `PaperLib.GFamilyQuandle.isGFamilyQuandle_def`, `PaperLib.GFamilyQuandle.isGFamilyQuandle_iff`,
  `PaperLib.GFamilyQuandle.act_one_of_injective`,
  `PaperLib.GFamilyQuandle.act_one_idem_of_act_mul`,
  `PaperLib.GFamilyQuandle.act_one_of_mul_injective`,
  `PaperLib.GFamilyQuandle.isGFamilyQuandle_of_injective_one`,
  `PaperLib.GFamilyQuandle.act_self`, `PaperLib.GFamilyQuandle.act_act_same`,
  `PaperLib.GFamilyQuandle.act_one`, `PaperLib.GFamilyQuandle.act_inv_cancel`,
  `PaperLib.GFamilyQuandle.act_cancel_inv`, `PaperLib.GFamilyQuandle.right_distrib`,
  `PaperLib.GFamilyQuandle.isInvolutory_fiberQuandle_of_sq_eq_one`,
  `PaperLib.GFamilyQuandle.isInvolutory_fiberQuandle_zmod2`,
  `PaperLib.GFamilyQuandle.isGFamilyQuandle_comap`: core identities, identity-axiom redundancy,
  fiber involutoriness, and group pullback.
- `PaperLib.GFamilyQuandle.isGFamilyQuandle_zmod2_of_isInvolutory`,
  `PaperLib.Rack.isCyclicType_def`, `PaperLib.Rack.isCyclicType_iff`,
  `PaperLib.Rack.IsCyclicType.minimalPeriod_eq`, `PaperLib.Rack.IsCyclicType.iterate_act_eq_id`,
  `PaperLib.Rack.isCyclicType_three_of_card_eq_three`,
  `PaperLib.ShelfEquiv.isCyclicType_iff`, `PaperLib.Quandle.isCyclicType_dihedral_three`,
  `PaperLib.Quandle.not_isCyclicType_dihedral_four_three`,
  `PaperLib.Quandle.not_isCyclicType_conj_perm_fin3_three`,
  `PaperLib.GFamilyQuandle.isGFamilyQuandle_zpow_act'`,
  `PaperLib.GFamilyQuandle.isGFamilyQuandle_zmod_of_iterate_act_eq`,
  `PaperLib.GFamilyQuandle.isGFamilyQuandle_zmod_of_isCyclicType`,
  `PaperLib.GFamilyQuandle.not_isTrivial_associatedQuandle_perm_fin3`,
  `PaperLib.GFamilyQuandle.not_isTrivial_associatedQuandle_dihedral_three`: standard family
  constructions, cyclic-type invariance and sharpness witnesses, and `[Nontrivial]` witnesses.

## References

- A. Ishii, M. Iwakiri, Y. Jang, and K. Oshiro, *A $G$-family of quandles and handlebody-knots*,
  Illinois J. Math. **57** (2013), no. 3, 817–838, `doi:10.1215/ijm/1415023512`.
- D. Joyce, *A classifying invariant of knots, the knot quandle*, J. Pure Appl. Algebra **23**
  (1982), no. 1, 37–65, `doi:10.1016/0022-4049(82)90077-9`.
- L. H. Kauffman, *Knots and Physics*, Series on Knots and Everything **1**, World Scientific,
  Singapore, 1991.

## Tags

quandle, G-family of quandles, cyclic-type quandle, associated quandle, handlebody-knot
-/

public section

open scoped Quandles

namespace PaperLib

/-! ### Axioms and Typeclass for $G$-Families of Quandles -/

/-- A right-acting family of binary operations `act : G → X → X → X`, written mathematically as
$(x, y) \mapsto x *^g y = \mathrm{act}\;g\;x\;y$, is a **$G$-family of quandles** if for all
$g, h \in G$ and $x, y, z \in X$: $x *^g x = x$, $(x *^g y) *^h y = x *^{gh} y$, $x *^1 y = x$,
and $(x *^g y) *^h z = (x *^h z) *^{h^{-1}gh} (y *^h z)$. -/
@[expose] def GFamilyQuandle.IsGFamilyQuandle {G X : Type*} [Group G] (act : G → X → X → X) :
    Prop :=
  (∀ (g : G) (x : X), act g x x = x) ∧
    (∀ (g h : G) (x y : X), act h (act g x y) y = act (g * h) x y) ∧
    (∀ x y : X, act 1 x y = x) ∧
    (∀ (g h : G) (x y z : X), act h (act g x y) z = act (h⁻¹ * g * h) (act h x z) (act h y z))

/-- Typeclass equipping a carrier `X` with a right-acting $G$-family of quandles structure
`act : G → X → X → X` satisfying `PaperLib.GFamilyQuandle.IsGFamilyQuandle`. -/
class GFamilyQuandle (G : Type*) [Group G] (X : Type*) where
  /-- Right-acting $G$-indexed binary operation $(g, x, y) \mapsto x *^g y$. -/
  act : G → X → X → X
  /-- Proof that `act` satisfies the four axioms of a $G$-family of quandles. -/
  isGFamilyQuandle : GFamilyQuandle.IsGFamilyQuandle act

namespace GFamilyQuandle

section OneAxiom
variable {G X : Type*} [One G]
/-- If `x ↦ act 1 x y` is idempotent and injective for every `y : X`, then `act 1 x y = x` for
all `x, y : X`. -/
theorem act_one_of_injective {act : G → X → X → X}
    (h_idem : ∀ x y : X, act 1 (act 1 x y) y = act 1 x y)
    (h_inj : ∀ y : X, Function.Injective (fun x ↦ act 1 x y)) :
    ∀ x y : X, act 1 x y = x := fun x y ↦ h_inj y (h_idem x y)
end OneAxiom

section MulOneAxiom
/-- Over any `[MulOneClass G]`, the composition law `(x *^g y) *^h y = x *^{g * h} y` forces
idempotence of the identity action `(x *^1 y) *^1 y = x *^1 y`. -/
theorem act_one_idem_of_act_mul {G X : Type*} [MulOneClass G] {act : G → X → X → X}
    (h_mul : ∀ (g h : G) (x y : X), act h (act g x y) y = act (g * h) x y) (x y : X) :
    act 1 (act 1 x y) y = act 1 x y := by
  rw [h_mul, one_mul]

/-- Over any `[MulOneClass G]`, if `act` satisfies `(x *^g y) *^h y = x *^{g * h} y` and each
map `x ↦ act 1 x y` is injective, then `act 1 x y = x` for all `x, y : X`. -/
theorem act_one_of_mul_injective {G X : Type*} [MulOneClass G] {act : G → X → X → X}
    (h_mul : ∀ (g h : G) (x y : X), act h (act g x y) y = act (g * h) x y)
    (h_inj : ∀ y : X, Function.Injective (fun x ↦ act 1 x y)) (x y : X) :
    act 1 x y = x :=
  act_one_of_injective (act_one_idem_of_act_mul h_mul) h_inj x y
end MulOneAxiom

section RawAxioms
variable {G X : Type*} [Group G]
/-- Definitional unfolding of `PaperLib.GFamilyQuandle.IsGFamilyQuandle`. -/
theorem isGFamilyQuandle_def (act : G → X → X → X) :
    IsGFamilyQuandle act =
      ((∀ (g : G) (x : X), act g x x = x) ∧
        (∀ (g h : G) (x y : X), act h (act g x y) y = act (g * h) x y) ∧
        (∀ x y : X, act 1 x y = x) ∧
        (∀ (g h : G) (x y z : X),
          act h (act g x y) z = act (h⁻¹ * g * h) (act h x z) (act h y z))) := rfl

/-- Characterization of `PaperLib.GFamilyQuandle.IsGFamilyQuandle` via its four axioms. -/
@[grind =] theorem isGFamilyQuandle_iff (act : G → X → X → X) :
    IsGFamilyQuandle act ↔
      (∀ (g : G) (x : X), act g x x = x) ∧
        (∀ (g h : G) (x y : X), act h (act g x y) y = act (g * h) x y) ∧
        (∀ x y : X, act 1 x y = x) ∧
        (∀ (g h : G) (x y z : X),
          act h (act g x y) z = act (h⁻¹ * g * h) (act h x z) (act h y z)) := Iff.rfl

/-- Computable decidability of `PaperLib.GFamilyQuandle.IsGFamilyQuandle` on finite carriers. -/
instance instDecidableIsGFamilyQuandle [Fintype G] [Fintype X] [DecidableEq X]
    (act : G → X → X → X) : Decidable (IsGFamilyQuandle act) := by
  unfold IsGFamilyQuandle; infer_instance

/-- Criterion for `PaperLib.GFamilyQuandle.IsGFamilyQuandle` deducing `act 1 x y = x` from
injectivity of `x ↦ act 1 x y` and the group-composition law at `1`. -/
theorem isGFamilyQuandle_of_injective_one {act : G → X → X → X}
    (h_self : ∀ (g : G) (x : X), act g x x = x)
    (h_mul : ∀ (g h : G) (x y : X), act h (act g x y) y = act (g * h) x y)
    (h_inj : ∀ y : X, Function.Injective (fun x ↦ act 1 x y))
    (h_dist : ∀ (g h : G) (x y z : X),
      act h (act g x y) z = act (h⁻¹ * g * h) (act h x z) (act h y z)) :
    IsGFamilyQuandle act :=
  ⟨h_self, h_mul, act_one_of_mul_injective h_mul h_inj, h_dist⟩
end RawAxioms

section TypeclassAPI
variable {G X : Type*} [Group G] [GFamilyQuandle G X]
/-- Idempotency $x *^g x = x$ in a $G$-family of quandles. -/
@[simp, grind =] theorem act_self (g : G) (x : X) : act g x x = x :=
  (isGFamilyQuandle (G := G) (X := X)).1 g x

/-- Right-action composition $(x *^g y) *^h y = x *^{gh} y$ with the same acting element `y`. -/
@[simp, grind =] theorem act_act_same (g h : G) (x y : X) : act h (act g x y) y = act (g * h) x y :=
  (isGFamilyQuandle (G := G) (X := X)).2.1 g h x y

/-- Triviality of the identity group element action $x *^1 y = x$. -/
@[simp, grind =] theorem act_one (x y : X) : act (1 : G) x y = x :=
  (isGFamilyQuandle (G := G) (X := X)).2.2.1 x y

/-- Right-inverse cancellation $(x *^g y) *^{g^{-1}} y = x$. -/
@[grind =] theorem act_inv_cancel (g : G) (x y : X) : act g⁻¹ (act g x y) y = x := by
  rw [act_act_same, mul_inv_cancel, act_one]

/-- Left-inverse cancellation $(x *^{g^{-1}} y) *^g y = x$. -/
@[grind =] theorem act_cancel_inv (g : G) (x y : X) : act g (act g⁻¹ x y) y = x := by
  rw [act_act_same, inv_mul_cancel, act_one]

/-- Twisted right self-distributivity $(x *^g y) *^h z = (x *^h z) *^{h^{-1}gh} (y *^h z)$. -/
theorem right_distrib (g h : G) (x y z : X) :
    act h (act g x y) z = act (h⁻¹ * g * h) (act h x z) (act h y z) :=
  (isGFamilyQuandle (G := G) (X := X)).2.2.2 g h x y z
end TypeclassAPI

section PermAndFiber
/-- For each `g : G` and `y : X`, the right action `x ↦ act g x y` is a permutation of `X` with
inverse `x ↦ act g⁻¹ x y`. -/
@[expose] def actEquiv (G : Type*) [Group G] {X : Type*} [GFamilyQuandle G X] (g : G) (y : X) :
    X ≃ X where
  toFun x := act g x y
  invFun x := act g⁻¹ x y
  left_inv x := act_inv_cancel g x y
  right_inv x := act_cancel_inv g x y

/-- Evaluation of `PaperLib.GFamilyQuandle.actEquiv G g y` at `x : X`. -/
@[simp, grind =] theorem actEquiv_apply (G : Type*) [Group G] {X : Type*} [GFamilyQuandle G X]
    (g : G) (y x : X) : actEquiv G g y x = act g x y := rfl

/-- Evaluation of `(PaperLib.GFamilyQuandle.actEquiv G g y).symm` at `x : X`. -/
@[simp, grind =] theorem actEquiv_symm_apply (G : Type*) [Group G] {X : Type*} [GFamilyQuandle G X]
    (g : G) (y x : X) : (actEquiv G g y).symm x = act g⁻¹ x y := rfl

/-- Inverse of `PaperLib.GFamilyQuandle.actEquiv G g y` equals
`PaperLib.GFamilyQuandle.actEquiv G g⁻¹ y`. -/
theorem actEquiv_symm (G : Type*) [Group G] {X : Type*} [GFamilyQuandle G X] (g : G) (y : X) :
    (actEquiv G g y).symm = actEquiv G g⁻¹ y := by ext x; rfl

/-- At `1 : G`, `PaperLib.GFamilyQuandle.actEquiv G 1 y` is the identity equivalence
`Equiv.refl X`. -/
@[simp] theorem actEquiv_one (G : Type*) [Group G] {X : Type*} [GFamilyQuandle G X] (y : X) :
    actEquiv G (1 : G) y = Equiv.refl X := by ext x; simp

/-- Compatibility of `PaperLib.GFamilyQuandle.actEquiv` with group multiplication in diagram
order. -/
theorem actEquiv_mul (G : Type*) [Group G] {X : Type*} [GFamilyQuandle G X] (g h : G) (y : X) :
    actEquiv G (g * h) y = (actEquiv G g y).trans (actEquiv G h y) := by ext x; simp

/-- Type wrapper equipping a $G$-family of quandles `X` with the single fiber quandle structure
at a fixed group element `g : G`, given in left-action notation by `y ◃ x = act g x y`. -/
@[ext] structure FiberQuandle (G : Type*) (X : Type*) (g : G) where
  /-- Wraps an element of `X` into the fiber `PaperLib.GFamilyQuandle.FiberQuandle G X g`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace FiberQuandle
section Carrier
variable {G X : Type*} {g : G}
/-- Extracting `.val` after `PaperLib.GFamilyQuandle.FiberQuandle.ofVal` recovers `x`. -/
@[simp] theorem val_ofVal (x : X) : (ofVal (G := G) (g := g) x).val = x := rfl

/-- Wrapping `x.val` via `PaperLib.GFamilyQuandle.FiberQuandle.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : FiberQuandle G X g) : ofVal x.val = x := rfl

variable (G X g) in
/-- Canonical bijection between `PaperLib.GFamilyQuandle.FiberQuandle G X g` and `X`. -/
@[expose] def equiv : FiberQuandle G X g ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `PaperLib.GFamilyQuandle.FiberQuandle.equiv G X g`. -/
@[simp, grind =] theorem equiv_apply (x : FiberQuandle G X g) : equiv G X g x = x.val := rfl

/-- Evaluation of `(PaperLib.GFamilyQuandle.FiberQuandle.equiv G X g).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv G X g).symm x = ofVal x := rfl

/-- `PaperLib.GFamilyQuandle.FiberQuandle G X g` is nonempty whenever `X` is nonempty. -/
instance instNonempty [h : Nonempty X] : Nonempty (FiberQuandle G X g) := h.map ofVal

/-- `PaperLib.GFamilyQuandle.FiberQuandle G X g` is inhabited whenever `X` is inhabited. -/
instance instInhabited [Inhabited X] : Inhabited (FiberQuandle G X g) := ⟨ofVal default⟩

/-- `PaperLib.GFamilyQuandle.FiberQuandle G X g` is a subsingleton whenever `X` is. -/
instance instSubsingleton [Subsingleton X] : Subsingleton (FiberQuandle G X g) :=
  (equiv G X g).injective.subsingleton

/-- `PaperLib.GFamilyQuandle.FiberQuandle G X g` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (FiberQuandle G X g) :=
  (equiv G X g).symm.injective.nontrivial

/-- `PaperLib.GFamilyQuandle.FiberQuandle G X g` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (FiberQuandle G X g) :=
  Finite.of_equiv X (equiv G X g).symm

/-- `PaperLib.GFamilyQuandle.FiberQuandle G X g` carries a canonical `Fintype` structure whenever
`X` does. -/
instance instFintype [Fintype X] : Fintype (FiberQuandle G X g) :=
  Fintype.ofEquiv X (equiv G X g).symm

/-- `PaperLib.GFamilyQuandle.FiberQuandle G X g` inherits decidable equality from `X`. -/
instance instDecidableEq [DecidableEq X] : DecidableEq (FiberQuandle G X g) :=
  (equiv G X g).decidableEq
end Carrier

section QuandleInstance
variable {G X : Type*} [Group G] [GFamilyQuandle G X] {g : G}
/-- For every `g : G`, `(X, *^g)` is a quandle with `y ◃ x = act g x y` and
`y ◃⁻¹ x = act g⁻¹ x y`. -/
instance instQuandle : Quandle (FiberQuandle G X g) where
  act y x := ofVal (GFamilyQuandle.act g x.val y.val)
  invAct y x := ofVal (GFamilyQuandle.act g⁻¹ x.val y.val)
  self_distrib := FiberQuandle.ext (by dsimp only; rw [right_distrib, inv_mul_cancel, one_mul])
  left_inv y x := FiberQuandle.ext (act_inv_cancel g x.val y.val)
  right_inv y x := FiberQuandle.ext (act_cancel_inv g x.val y.val)
  fix := FiberQuandle.ext (act_self g _)

/-- Forward quandle operation on `PaperLib.GFamilyQuandle.FiberQuandle G X g`:
`y ◃ x = ofVal (act g x.val y.val)`. -/
@[simp, grind =] theorem act_eq (y x : FiberQuandle G X g) :
    y ◃ x = ofVal (GFamilyQuandle.act g x.val y.val) := rfl

/-- Inverse quandle operation on `PaperLib.GFamilyQuandle.FiberQuandle G X g`:
`y ◃⁻¹ x = ofVal (act g⁻¹ x.val y.val)`. -/
@[simp, grind =] theorem invAct_eq (y x : FiberQuandle G X g) :
    y ◃⁻¹ x = ofVal (GFamilyQuandle.act g⁻¹ x.val y.val) := rfl
end QuandleInstance
end FiberQuandle

/-- Whenever `g ^ 2 = 1` in `G`, the fiber quandle `PaperLib.GFamilyQuandle.FiberQuandle G X g` is
involutory. -/
theorem isInvolutory_fiberQuandle_of_sq_eq_one {G X : Type*} [Group G] [GFamilyQuandle G X]
    {g : G} (hg : g ^ 2 = 1) : Rack.IsInvolutory (FiberQuandle G X g) := by
  intro y x; ext; simp [← sq, hg]

/-- In any `(Multiplicative (ZMod 2))`-family of quandles `X`, the nontrivial fiber quandle at
`Multiplicative.ofAdd 1` is involutory. -/
theorem isInvolutory_fiberQuandle_zmod2 {X : Type*} [GFamilyQuandle (Multiplicative (ZMod 2)) X] :
    Rack.IsInvolutory (FiberQuandle (Multiplicative (ZMod 2)) X (Multiplicative.ofAdd 1)) :=
  isInvolutory_fiberQuandle_of_sq_eq_one (by decide)
end PermAndFiber
end GFamilyQuandle

/-! ### Morphisms, Equivalences, and Group Pullback -/

/-- Bundled homomorphism between $G$-families of quandles `X` and `Y`, preserving `act g` for
every `g : G`. -/
structure GFamilyQuandleHom (G : Type*) [Group G] (X Y : Type*)
    [GFamilyQuandle G X] [GFamilyQuandle G Y] where
  /-- Underlying function of the homomorphism. -/
  toFun : X → Y
  /-- Preservation of the $G$-indexed right action `act g` for every `g : G`. -/
  map_act' : ∀ (g : G) (x y : X),
    toFun (GFamilyQuandle.act g x y) = GFamilyQuandle.act g (toFun x) (toFun y)

namespace GFamilyQuandleHom
variable {G : Type*} [Group G] {X Y Z W : Type*}
  [GFamilyQuandle G X] [GFamilyQuandle G Y] [GFamilyQuandle G Z] [GFamilyQuandle G W]
/-- `FunLike` instance for `PaperLib.GFamilyQuandleHom`. -/
instance instFunLike : FunLike (GFamilyQuandleHom G X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- `f.toFun` agrees with coercing `f` to a function. -/
@[simp] theorem toFun_eq_coe (f : GFamilyQuandleHom G X Y) : f.toFun = f := rfl

/-- Two $G$-family quandle homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f₁ f₂ : GFamilyQuandleHom G X Y} (h : ∀ x : X, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Every $G$-family quandle homomorphism intertwines `PaperLib.GFamilyQuandle.act g`. -/
@[simp, grind =] theorem map_act (f : GFamilyQuandleHom G X Y) (g : G) (x y : X) :
    f (GFamilyQuandle.act g x y) = GFamilyQuandle.act g (f x) (f y) := f.map_act' g x y

/-- Every $G$-family quandle homomorphism intertwines `PaperLib.GFamilyQuandle.actEquiv`. -/
theorem map_actEquiv (f : GFamilyQuandleHom G X Y) (g : G) (y x : X) :
    f (GFamilyQuandle.actEquiv G g y x) = GFamilyQuandle.actEquiv G g (f y) (f x) :=
  f.map_act g x y

variable (G X) in
/-- Identity $G$-family quandle homomorphism on `X`. -/
@[expose] def id : GFamilyQuandleHom G X X := ⟨_root_.id, fun _ _ _ ↦ rfl⟩

/-- `PaperLib.GFamilyQuandleHom G X X` is inhabited by `PaperLib.GFamilyQuandleHom.id G X`. -/
instance instInhabited : Inhabited (GFamilyQuandleHom G X X) := ⟨id G X⟩

/-- Evaluation of `PaperLib.GFamilyQuandleHom.id G X`. -/
@[simp, grind =] theorem id_apply (x : X) : id G X x = x := rfl

/-- Coercion of `PaperLib.GFamilyQuandleHom.id G X` to a function is `id`. -/
@[simp] theorem coe_id : ⇑(id G X) = _root_.id := rfl

/-- Composition of $G$-family quandle homomorphisms. -/
@[expose] def comp (f₂ : GFamilyQuandleHom G Y Z) (f₁ : GFamilyQuandleHom G X Y) :
    GFamilyQuandleHom G X Z := ⟨f₂ ∘ f₁, fun g x y ↦ by simp⟩

/-- Evaluation of `f₂.comp f₁` at `x : X`. -/
@[simp, grind =] theorem comp_apply (f₂ : GFamilyQuandleHom G Y Z) (f₁ : GFamilyQuandleHom G X Y)
    (x : X) : f₂.comp f₁ x = f₂ (f₁ x) := rfl

/-- Function coercion of `f₂.comp f₁` equals `f₂ ∘ f₁`. -/
@[simp] theorem coe_comp (f₂ : GFamilyQuandleHom G Y Z) (f₁ : GFamilyQuandleHom G X Y) :
    ⇑(f₂.comp f₁) = f₂ ∘ f₁ := rfl

/-- Right identity law for `PaperLib.GFamilyQuandleHom.comp`. -/
@[simp] theorem comp_id (f : GFamilyQuandleHom G X Y) : f.comp (id G X) = f := by ext; rfl

/-- Left identity law for `PaperLib.GFamilyQuandleHom.comp`. -/
@[simp] theorem id_comp (f : GFamilyQuandleHom G X Y) : (id G Y).comp f = f := by ext; rfl

/-- Associativity of composition for $G$-family quandle homomorphisms. -/
theorem comp_assoc (f₃ : GFamilyQuandleHom G Z W) (f₂ : GFamilyQuandleHom G Y Z)
    (f₁ : GFamilyQuandleHom G X Y) : (f₃.comp f₂).comp f₁ = f₃.comp (f₂.comp f₁) := by ext; rfl

/-- Induced quandle homomorphism on the fiber quandles at `g : G`. -/
@[expose] def toFiberShelfHom (f : GFamilyQuandleHom G X Y) (g : G) :
    GFamilyQuandle.FiberQuandle G X g →◃ GFamilyQuandle.FiberQuandle G Y g :=
  ⟨fun x ↦ GFamilyQuandle.FiberQuandle.ofVal (f x.val), by intro y x; ext; simp⟩

/-- Evaluation of `PaperLib.GFamilyQuandleHom.toFiberShelfHom`. -/
@[simp, grind =] theorem toFiberShelfHom_apply (f : GFamilyQuandleHom G X Y) (g : G)
    (x : GFamilyQuandle.FiberQuandle G X g) :
    f.toFiberShelfHom g x = GFamilyQuandle.FiberQuandle.ofVal (f x.val) := rfl
end GFamilyQuandleHom

/-- Bundled isomorphism between $G$-families of quandles `X` and `Y`: a bijection `X ≃ Y`
preserving `PaperLib.GFamilyQuandle.act g` for every `g : G`. -/
structure GFamilyQuandleEquiv (G : Type*) [Group G] (X Y : Type*)
    [GFamilyQuandle G X] [GFamilyQuandle G Y] extends X ≃ Y, GFamilyQuandleHom G X Y
/-- Underlying bijection `X ≃ Y` of a `PaperLib.GFamilyQuandleEquiv`. -/
add_decl_doc GFamilyQuandleEquiv.toEquiv
/-- Underlying homomorphism `PaperLib.GFamilyQuandleHom G X Y` of a
`PaperLib.GFamilyQuandleEquiv`. -/
add_decl_doc GFamilyQuandleEquiv.toGFamilyQuandleHom

namespace GFamilyQuandleEquiv
variable {G : Type*} [Group G] {X Y Z W : Type*}
  [GFamilyQuandle G X] [GFamilyQuandle G Y] [GFamilyQuandle G Z] [GFamilyQuandle G W]
/-- `EquivLike` instance for `PaperLib.GFamilyQuandleEquiv`. -/
instance instEquivLike : EquivLike (GFamilyQuandleEquiv G X Y) X Y where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

/-- `e.toEquiv` coincides with coercing `e` to `X ≃ Y`. -/
@[simp] theorem toEquiv_eq_coe (e : GFamilyQuandleEquiv G X Y) : e.toEquiv = e := rfl

/-- Coercion of `(e : X ≃ Y)` to a function agrees with `e`. -/
@[simp] theorem coe_toEquiv (e : GFamilyQuandleEquiv G X Y) : ⇑(e : X ≃ Y) = e := rfl

/-- Coercion of `e.toGFamilyQuandleHom` to a function agrees with `e`. -/
@[simp] theorem coe_toGFamilyQuandleHom (e : GFamilyQuandleEquiv G X Y) :
    ⇑e.toGFamilyQuandleHom = e := rfl

/-- `e.toFun` agrees with coercing `e` to a function. -/
@[simp] theorem toFun_eq_coe (e : GFamilyQuandleEquiv G X Y) : e.toFun = e := rfl

/-- Two $G$-family quandle equivalences are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : GFamilyQuandleEquiv G X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Every $G$-family quandle equivalence intertwines `PaperLib.GFamilyQuandle.act g`. -/
@[simp, grind =] theorem map_act (e : GFamilyQuandleEquiv G X Y) (g : G) (x y : X) :
    e (GFamilyQuandle.act g x y) = GFamilyQuandle.act g (e x) (e y) := e.map_act' g x y

/-- Bijectivity of a $G$-family quandle equivalence. -/
protected theorem bijective (e : GFamilyQuandleEquiv G X Y) : Function.Bijective e :=
  EquivLike.bijective e

/-- Injectivity of a $G$-family quandle equivalence. -/
protected theorem injective (e : GFamilyQuandleEquiv G X Y) : Function.Injective e :=
  EquivLike.injective e

/-- Surjectivity of a $G$-family quandle equivalence. -/
protected theorem surjective (e : GFamilyQuandleEquiv G X Y) : Function.Surjective e :=
  EquivLike.surjective e

variable (G X) in
/-- Identity $G$-family quandle equivalence on `X`. -/
@[expose, refl] def refl : GFamilyQuandleEquiv G X X :=
  { Equiv.refl X with map_act' _ _ _ := rfl }

/-- `PaperLib.GFamilyQuandleEquiv G X X` is inhabited by
`PaperLib.GFamilyQuandleEquiv.refl G X`. -/
instance instInhabited : Inhabited (GFamilyQuandleEquiv G X X) := ⟨refl G X⟩

/-- Evaluation of `PaperLib.GFamilyQuandleEquiv.refl G X`. -/
@[simp, grind =] theorem refl_apply (x : X) : refl G X x = x := rfl

/-- Coercion of `PaperLib.GFamilyQuandleEquiv.refl G X` to a function is `id`. -/
@[simp] theorem coe_refl : ⇑(refl G X) = _root_.id := rfl

/-- Inverse $G$-family quandle equivalence. -/
@[expose, symm] def symm (e : GFamilyQuandleEquiv G X Y) : GFamilyQuandleEquiv G Y X :=
  { e.toEquiv.symm with
    map_act' g u v := e.injective <| by
      change e (e.invFun (GFamilyQuandle.act g u v)) =
        e (GFamilyQuandle.act g (e.invFun u) (e.invFun v))
      rw [e.map_act]
      exact (e.right_inv (GFamilyQuandle.act g u v)).trans
        (congrArg₂ (GFamilyQuandle.act g) (e.right_inv u).symm (e.right_inv v).symm) }

/-- Coercion of `(e : X ≃ Y).symm` to a function agrees with `e.symm`. -/
@[simp] theorem coe_toEquiv_symm (e : GFamilyQuandleEquiv G X Y) : ⇑(e : X ≃ Y).symm = e.symm := rfl

/-- `e.invFun` agrees with `e.symm`. -/
@[simp] theorem invFun_eq_symm (e : GFamilyQuandleEquiv G X Y) : e.invFun = e.symm := rfl

/-- Taking `PaperLib.GFamilyQuandleEquiv.symm` twice recovers `e`. -/
@[simp, grind =] theorem symm_symm (e : GFamilyQuandleEquiv G X Y) : e.symm.symm = e := rfl

/-- Left-inverse cancellation `e.symm (e x) = x`. -/
@[simp, grind =] theorem symm_apply_apply (e : GFamilyQuandleEquiv G X Y) (x : X) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x

/-- Right-inverse cancellation `e (e.symm y) = y`. -/
@[simp, grind =] theorem apply_symm_apply (e : GFamilyQuandleEquiv G X Y) (y : Y) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

/-- Inverse of `PaperLib.GFamilyQuandleEquiv.refl G X` is itself. -/
@[simp] theorem refl_symm : (refl G X).symm = refl G X := rfl

/-- Composition of $G$-family quandle equivalences in diagram order. -/
@[expose, trans] def trans (e₁ : GFamilyQuandleEquiv G X Y) (e₂ : GFamilyQuandleEquiv G Y Z) :
    GFamilyQuandleEquiv G X Z :=
  { e₁.toEquiv.trans e₂.toEquiv with map_act' g x y := by simp }

/-- Evaluation of `e₁.trans e₂` at `x : X`. -/
@[simp, grind =] theorem trans_apply (e₁ : GFamilyQuandleEquiv G X Y)
    (e₂ : GFamilyQuandleEquiv G Y Z) (x : X) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Function coercion of `e₁.trans e₂` equals `e₂ ∘ e₁`. -/
@[simp] theorem coe_trans (e₁ : GFamilyQuandleEquiv G X Y) (e₂ : GFamilyQuandleEquiv G Y Z) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Evaluation of `(e₁.trans e₂).symm` at `z : Z`. -/
@[simp] theorem symm_trans_apply (e₁ : GFamilyQuandleEquiv G X Y) (e₂ : GFamilyQuandleEquiv G Y Z)
    (z : Z) : (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- Right identity law for `PaperLib.GFamilyQuandleEquiv.trans`. -/
@[simp, grind =] theorem trans_refl (e : GFamilyQuandleEquiv G X Y) : e.trans (refl G Y) = e := by
  ext; rfl

/-- Left identity law for `PaperLib.GFamilyQuandleEquiv.trans`. -/
@[simp, grind =] theorem refl_trans (e : GFamilyQuandleEquiv G X Y) : (refl G X).trans e = e := by
  ext; rfl

/-- Associativity of `PaperLib.GFamilyQuandleEquiv.trans`. -/
theorem trans_assoc (e₁ : GFamilyQuandleEquiv G X Y) (e₂ : GFamilyQuandleEquiv G Y Z)
    (e₃ : GFamilyQuandleEquiv G Z W) : (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by
  ext; rfl

/-- Composing `e.symm` followed by `e` yields `PaperLib.GFamilyQuandleEquiv.refl G Y`. -/
@[simp, grind =] theorem symm_trans_self (e : GFamilyQuandleEquiv G X Y) :
    e.symm.trans e = refl G Y := by ext; simp

/-- Composing `e` followed by `e.symm` yields `PaperLib.GFamilyQuandleEquiv.refl G X`. -/
@[simp, grind =] theorem self_trans_symm (e : GFamilyQuandleEquiv G X Y) :
    e.trans e.symm = refl G X := by ext; simp

/-- Upgrades any bijective `PaperLib.GFamilyQuandleHom` to a `PaperLib.GFamilyQuandleEquiv`. -/
@[expose] noncomputable def ofBijective (f : GFamilyQuandleHom G X Y) (hf : Function.Bijective f) :
    GFamilyQuandleEquiv G X Y := { Equiv.ofBijective f hf with map_act' := f.map_act }

/-- Evaluation of `PaperLib.GFamilyQuandleEquiv.ofBijective f hf`. -/
@[simp, grind =] theorem ofBijective_apply (f : GFamilyQuandleHom G X Y)
    (hf : Function.Bijective f) (x : X) : ofBijective f hf x = f x := rfl

/-- Induced quandle isomorphism on the fiber quandles at `g : G`. -/
@[expose] def toFiberShelfEquiv (e : GFamilyQuandleEquiv G X Y) (g : G) :
    GFamilyQuandle.FiberQuandle G X g ≃◃ GFamilyQuandle.FiberQuandle G Y g :=
  { (GFamilyQuandle.FiberQuandle.equiv G X g).trans
      (e.toEquiv.trans (GFamilyQuandle.FiberQuandle.equiv G Y g).symm) with
    map_act' := by intro y x; ext; simp }

/-- Evaluation of `PaperLib.GFamilyQuandleEquiv.toFiberShelfEquiv`. -/
@[simp, grind =] theorem toFiberShelfEquiv_apply (e : GFamilyQuandleEquiv G X Y) (g : G)
    (x : GFamilyQuandle.FiberQuandle G X g) :
    e.toFiberShelfEquiv g x = GFamilyQuandle.FiberQuandle.ofVal (e x.val) := rfl
end GFamilyQuandleEquiv

namespace GFamilyQuandle
section Comap

/-- Pulling a $G$-family of quandles back along a group homomorphism `φ : H →* G` yields an
$H$-family of quandles on the same carrier. -/
theorem isGFamilyQuandle_comap {G H X : Type*} [Group G] [Group H] {act : G → X → X → X}
    (φ : H →* G) (h : IsGFamilyQuandle act) : IsGFamilyQuandle (fun k ↦ act (φ k)) :=
  ⟨fun k x ↦ h.1 (φ k) x, fun k₁ k₂ x y ↦ by dsimp only; rw [h.2.1, φ.map_mul],
   fun x y ↦ by dsimp only; rw [φ.map_one, h.2.2.1],
   fun k₁ k₂ x y z ↦ by dsimp only; rw [h.2.2.2, φ.map_mul, φ.map_mul, φ.map_inv]⟩

/-- Type wrapper equipping `X` with the $H$-family of quandles pulled back along `φ : H →* G`. -/
@[ext] structure Comap {G H : Type*} [Group G] [Group H] (φ : H →* G) (X : Type*) where
  /-- Wraps an element of `X` into `PaperLib.GFamilyQuandle.Comap φ X`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace Comap
variable {G H : Type*} [Group G] [Group H] {φ : H →* G} {X : Type*}
/-- Extracting `.val` after `PaperLib.GFamilyQuandle.Comap.ofVal` recovers `x`. -/
@[simp] theorem val_ofVal (x : X) : (ofVal (φ := φ) x).val = x := rfl

/-- Wrapping `x.val` via `PaperLib.GFamilyQuandle.Comap.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : Comap φ X) : ofVal x.val = x := rfl

variable (φ X) in
/-- Canonical bijection between `PaperLib.GFamilyQuandle.Comap φ X` and `X`. -/
@[expose] def equiv : Comap φ X ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `PaperLib.GFamilyQuandle.Comap.equiv φ X`. -/
@[simp, grind =] theorem equiv_apply (x : Comap φ X) : equiv φ X x = x.val := rfl

/-- Evaluation of `(PaperLib.GFamilyQuandle.Comap.equiv φ X).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv φ X).symm x = ofVal x := rfl

/-- Pullback $H$-family of quandles instance on `PaperLib.GFamilyQuandle.Comap φ X` from
`[PaperLib.GFamilyQuandle G X]`. -/
instance instGFamilyQuandle [GFamilyQuandle G X] : GFamilyQuandle H (Comap φ X) where
  act k x y := ofVal (GFamilyQuandle.act (φ k) x.val y.val)
  isGFamilyQuandle :=
    ⟨fun k x ↦ Comap.ext (act_self (φ k) x.val),
     fun k₁ k₂ x y ↦ Comap.ext (by dsimp only; rw [act_act_same, φ.map_mul]),
     fun x y ↦ Comap.ext (by dsimp only; rw [φ.map_one, act_one]),
     fun k₁ k₂ x y z ↦
       Comap.ext (by dsimp only; rw [right_distrib, φ.map_mul, φ.map_mul, φ.map_inv])⟩

/-- Evaluation of `PaperLib.GFamilyQuandle.act` on `PaperLib.GFamilyQuandle.Comap φ X`. -/
@[simp, grind =] theorem act_eq [GFamilyQuandle G X] (k : H) (x y : Comap φ X) :
    GFamilyQuandle.act k x y = ofVal (GFamilyQuandle.act (φ k) x.val y.val) := rfl
end Comap
end Comap
end GFamilyQuandle

/-! ### Standard Constructions: Trivial, Involutory $\mathbb{Z}/2\mathbb{Z}$, and Cyclic-Type -/

namespace Rack
open _root_.Rack

/-- A finite quandle `X` of cardinality `n ≥ 2` is of **cyclic type** `n` (Tamaru) if for every
`y : X`, the elementary inner action `Shelf.act y` acts transitively on `X \ {y}`, i.e., as a
single cycle of length `n - 1`. -/
@[expose] def IsCyclicType (X : Type*) [Quandle X] (n : ℕ) : Prop :=
  Finite X ∧ Nat.card X = n ∧ 2 ≤ n ∧
    ∀ y a b : X, a ≠ y → b ≠ y → ∃ k : ℕ, (Shelf.act y)^[k] a = b

/-- Definitional unfolding of `PaperLib.Rack.IsCyclicType`. -/
theorem isCyclicType_def (X : Type*) [Quandle X] (n : ℕ) :
    IsCyclicType X n =
      (Finite X ∧ Nat.card X = n ∧ 2 ≤ n ∧
        ∀ y a b : X, a ≠ y → b ≠ y → ∃ k : ℕ, (Shelf.act y)^[k] a = b) := rfl

/-- Characterization of `PaperLib.Rack.IsCyclicType X n`. -/
@[grind =] theorem isCyclicType_iff (X : Type*) [Quandle X] (n : ℕ) :
    IsCyclicType X n ↔
      Finite X ∧ Nat.card X = n ∧ 2 ≤ n ∧
        ∀ y a b : X, a ≠ y → b ≠ y → ∃ k : ℕ, (Shelf.act y)^[k] a = b := Iff.rfl

/-- Finiteness of `X` from `PaperLib.Rack.IsCyclicType X n`. -/
theorem IsCyclicType.finite {X : Type*} [Quandle X] {n : ℕ} (h : IsCyclicType X n) : Finite X :=
  h.1

/-- Cardinality `Nat.card X = n` from `PaperLib.Rack.IsCyclicType X n`. -/
theorem IsCyclicType.card_eq {X : Type*} [Quandle X] {n : ℕ} (h : IsCyclicType X n) :
    Nat.card X = n := h.2.1

/-- Parameter lower bound `2 ≤ n` from `PaperLib.Rack.IsCyclicType X n`. -/
theorem IsCyclicType.two_le {X : Type*} [Quandle X] {n : ℕ} (h : IsCyclicType X n) : 2 ≤ n :=
  h.2.2.1

/-- Strict positivity `0 < n - 1` from `PaperLib.Rack.IsCyclicType X n`. -/
theorem IsCyclicType.sub_one_pos {X : Type*} [Quandle X] {n : ℕ} (h : IsCyclicType X n) :
    0 < n - 1 := Nat.sub_pos_of_lt h.2.2.1

/-- For any `y ≠ a` in a quandle `X` of cyclic type `n`, the minimal period of `a` under
`Shelf.act y` equals `n - 1`. -/
theorem IsCyclicType.minimalPeriod_eq {X : Type*} [Quandle X] {n : ℕ} (h : IsCyclicType X n)
    {y a : X} (ha : a ≠ y) : Function.minimalPeriod (Shelf.act y) a = n - 1 := by
  classical
  have : Finite X := h.finite
  let : Fintype X := Fintype.ofFinite X
  let p := Function.minimalPeriod (Shelf.act y) a
  have hp_pos : 0 < p :=
    Function.minimalPeriod_pos_of_mem_periodicPts
      ((Rack.act' y).injective.mem_periodicPts a)
  have hfix : ∀ k : ℕ, (Shelf.act y)^[k] a ≠ y := fun k heq ↦ by
    have hinj : Function.Injective ((Shelf.act y)^[k]) := (Rack.act' y).injective.iterate k
    exact ha (hinj (heq.trans (Function.iterate_fixed (Quandle.fix (x := y)) k).symm))
  let f : Fin p → { x : X // x ≠ y } := fun i ↦ ⟨(Shelf.act y)^[i.1] a, hfix i.1⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ Fin.ext ?_, fun ⟨b, hb⟩ ↦ ?_⟩
    · exact Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt (congrArg Subtype.val hij)
    · obtain ⟨k, hk⟩ := h.2.2.2 y a b ha hb
      refine ⟨⟨k % p, Nat.mod_lt k hp_pos⟩, Subtype.ext ?_⟩
      dsimp only [f]
      rw [Function.iterate_mod_minimalPeriod_eq, hk]
  have hcard := Fintype.card_of_bijective hf_bij
  rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card, h.card_eq] at hcard
  exact hcard

/-- Every elementary inner action `Shelf.act y` in a cyclic-type quandle of parameter `n`
satisfies `(Shelf.act y)^[n - 1] = id`. -/
theorem IsCyclicType.iterate_act_eq_id {X : Type*} [Quandle X] {n : ℕ} (h : IsCyclicType X n)
    (y : X) : (Shelf.act y)^[n - 1] = id := by
  funext x
  by_cases hx : x = y
  · subst hx
    exact Function.iterate_fixed (Quandle.fix (x := x)) (n - 1)
  · rw [← h.minimalPeriod_eq hx, id_eq]
    exact Function.iterate_minimalPeriod

/-- Pointwise evaluation `(Shelf.act y)^[n - 1] x = x` for a cyclic-type quandle. -/
theorem IsCyclicType.iterate_act_eq {X : Type*} [Quandle X] {n : ℕ} (h : IsCyclicType X n)
    (y x : X) : (Shelf.act y)^[n - 1] x = x := congrFun (h.iterate_act_eq_id y) x

/-- Any `3`-element quandle in which `y ◃ a ≠ a` whenever `a ≠ y` is of cyclic type `3`. -/
theorem isCyclicType_three_of_card_eq_three {X : Type*} [Quandle X] [Finite X]
    (hcard : Nat.card X = 3) (hact : ∀ y a : X, a ≠ y → y ◃ a ≠ a) : IsCyclicType X 3 := by
  classical
  refine ⟨‹Finite X›, hcard, by decide, fun y a b ha hb ↦ ?_⟩
  by_cases hab : a = b
  · exact ⟨0, by simp [hab]⟩
  · refine ⟨1, ?_⟩
    rw [Function.iterate_one]
    by_contra hne
    let : Fintype X := Fintype.ofFinite X
    have hya : y ◃ a ≠ y := fun h ↦ ha ((Rack.act' y).injective (h.trans Quandle.fix.symm))
    have h4 : ({y, a, b, y ◃ a} : Finset X).card = 4 := by
      have hy_not : y ∉ ({a, b, y ◃ a} : Finset X) := by
        simp [ha.symm, hb.symm, hya.symm]
      have ha_not : a ∉ ({b, y ◃ a} : Finset X) := by
        simp [hab, (hact y a ha).symm]
      have hb_not : b ∉ ({y ◃ a} : Finset X) := by
        simp [Ne.symm hne]
      rw [Finset.card_insert_of_notMem hy_not, Finset.card_insert_of_notMem ha_not,
        Finset.card_insert_of_notMem hb_not, Finset.card_singleton]
    have hle : ({y, a, b, y ◃ a} : Finset X).card ≤ Fintype.card X := Finset.card_le_univ _
    rw [h4, ← Nat.card_eq_fintype_card, hcard] at hle
    omega
end Rack

private lemma shelfEquiv_map_iterate_act {U V : Type*} [Shelf U] [Shelf V] (f : U ≃◃ V)
    (k : ℕ) (u w : U) : f ((Shelf.act u)^[k] w) = (Shelf.act (f u))^[k] (f w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih]

/-- Quandle equivalences preserve `PaperLib.Rack.IsCyclicType`. -/
theorem ShelfEquiv.isCyclicType_iff {X Y : Type*} [Quandle X] [Quandle Y] (e : X ≃◃ Y) (n : ℕ) :
    Rack.IsCyclicType X n ↔ Rack.IsCyclicType Y n := by
  refine ⟨fun ⟨_, hcard, hn, htr⟩ ↦
    ⟨Finite.of_equiv X e.toEquiv, (Nat.card_congr e.toEquiv).symm.trans hcard, hn,
      fun y a b ha hb ↦ ?_⟩,
    fun ⟨_, hcard, hn, htr⟩ ↦
      ⟨Finite.of_equiv Y e.toEquiv.symm, (Nat.card_congr e.toEquiv).trans hcard, hn,
        fun y a b ha hb ↦ ?_⟩⟩
  · have ha' : e.symm a ≠ e.symm y := fun h ↦ ha (e.symm.injective h)
    have hb' : e.symm b ≠ e.symm y := fun h ↦ hb (e.symm.injective h)
    obtain ⟨k, hk⟩ := htr (e.symm y) (e.symm a) (e.symm b) ha' hb'
    refine ⟨k, ?_⟩
    have h1 := shelfEquiv_map_iterate_act e k (e.symm y) (e.symm a)
    rw [hk, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply] at h1
    exact h1.symm
  · have ha' : e a ≠ e y := fun h ↦ ha (e.injective h)
    have hb' : e b ≠ e y := fun h ↦ hb (e.injective h)
    obtain ⟨k, hk⟩ := htr (e y) (e a) (e b) ha' hb'
    refine ⟨k, ?_⟩
    have h1 := shelfEquiv_map_iterate_act e.symm k (e y) (e a)
    rw [hk, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply] at h1
    exact h1.symm

namespace Quandle
open _root_.Quandle

/-- Typeclass witness packaging `PaperLib.Rack.IsCyclicType X n` for canonical
$\mathbb{Z}/(n-1)\mathbb{Z}$ $G$-family synthesis. -/
class CyclicType (X : Type*) [Quandle X] (n : ℕ) : Prop where
  /-- Proof that `X` satisfies `PaperLib.Rack.IsCyclicType X n`. -/
  isCyclicType : Rack.IsCyclicType X n

/-- The three-element dihedral quandle `Quandle.Dihedral 3` is of cyclic type with parameter `3`. -/
theorem isCyclicType_dihedral_three : Rack.IsCyclicType (Dihedral 3) 3 := by
  refine Rack.isCyclicType_three_of_card_eq_three
    ((Nat.card_congr (Dihedral.equivZMod 3)).trans (Nat.card_zmod 3)) (fun y a ha heq ↦ ha ?_)
  have h1 := congrArg Dihedral.toZMod heq
  rw [Dihedral.toZMod_act] at h1
  apply Dihedral.ext
  generalize Dihedral.toZMod y = u, Dihedral.toZMod a = v at h1
  revert u v h1; decide

/-- Canonical `PaperLib.Quandle.CyclicType (Quandle.Dihedral 3) 3` instance. -/
instance instCyclicTypeDihedralThree : CyclicType (Dihedral 3) 3 :=
  ⟨isCyclicType_dihedral_three⟩

/-- `Quandle.Dihedral 4` is involutory yet not of cyclic type `3` (its cardinality is `4 ≠ 3`, and
its inner actions have $2$-cycles on `X \ {y}`). -/
theorem not_isCyclicType_dihedral_four_three : ¬ Rack.IsCyclicType (Dihedral 4) 3 := fun h ↦ by
  have hcard : Nat.card (Dihedral 4) = 3 := h.card_eq
  rw [Nat.card_congr (Dihedral.equivZMod 4), Nat.card_zmod 4] at hcard
  omega

/-- `Quandle.Conj (Equiv.Perm (Fin 3))` is not of cyclic type `3` (both its cardinality is
`6 ≠ 3`, and conjugation by a $3$-cycle acts as a $3$-cycle on transpositions). -/
theorem not_isCyclicType_conj_perm_fin3_three :
    ¬ Rack.IsCyclicType (Conj (Equiv.Perm (Fin 3))) 3 := fun h ↦ by
  have h2 := h.iterate_act_eq (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) (Equiv.swap (0 : Fin 3) 1)
  have h2' : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Conj (Equiv.Perm (Fin 3))) ◃
      ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Conj (Equiv.Perm (Fin 3))) ◃
        Equiv.swap (0 : Fin 3) 1) = Equiv.swap (0 : Fin 3) 1 := by
    simpa only [Nat.reduceSub, Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq] using h2
  simp only [conj_act_eq_conj] at h2'
  exact absurd h2' (by decide)
end Quandle

namespace GFamilyQuandle

section TrivialFamily
/-- The trivial action `(g, x, y) ↦ x` satisfies `PaperLib.GFamilyQuandle.IsGFamilyQuandle` for
every group `G` and type `X`. -/
theorem isGFamilyQuandle_trivial {G X : Type*} [Group G] :
    IsGFamilyQuandle (fun (_ : G) (x _ : X) ↦ x) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- Type wrapper equipping any type `X` with the trivial $G$-family of quandles `act g x y = x`. -/
@[ext] structure Trivial (G : Type*) (X : Type*) where
  /-- Wraps an element of `X` into `PaperLib.GFamilyQuandle.Trivial G X`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace Trivial
section Carrier
variable {G X : Type*}
/-- Extracting `.val` after `PaperLib.GFamilyQuandle.Trivial.ofVal` recovers `x`. -/
@[simp] theorem val_ofVal (x : X) : (ofVal (G := G) x).val = x := rfl

/-- Wrapping `x.val` via `PaperLib.GFamilyQuandle.Trivial.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : Trivial G X) : ofVal x.val = x := rfl

variable (G X) in
/-- Canonical bijection between `PaperLib.GFamilyQuandle.Trivial G X` and `X`. -/
@[expose] def equiv : Trivial G X ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `PaperLib.GFamilyQuandle.Trivial.equiv G X`. -/
@[simp, grind =] theorem equiv_apply (x : Trivial G X) : equiv G X x = x.val := rfl

/-- Evaluation of `(PaperLib.GFamilyQuandle.Trivial.equiv G X).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv G X).symm x = ofVal x := rfl

/-- `PaperLib.GFamilyQuandle.Trivial G X` is nonempty whenever `X` is nonempty. -/
instance instNonempty [h : Nonempty X] : Nonempty (Trivial G X) := h.map ofVal

/-- `PaperLib.GFamilyQuandle.Trivial G X` is inhabited whenever `X` is inhabited. -/
instance instInhabited [Inhabited X] : Inhabited (Trivial G X) := ⟨ofVal default⟩

/-- `PaperLib.GFamilyQuandle.Trivial G X` is a subsingleton whenever `X` is. -/
instance instSubsingleton [Subsingleton X] : Subsingleton (Trivial G X) :=
  (equiv G X).injective.subsingleton

/-- `PaperLib.GFamilyQuandle.Trivial G X` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (Trivial G X) :=
  (equiv G X).symm.injective.nontrivial

/-- `PaperLib.GFamilyQuandle.Trivial G X` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (Trivial G X) := Finite.of_equiv X (equiv G X).symm

/-- `PaperLib.GFamilyQuandle.Trivial G X` carries a canonical `Fintype` structure whenever `X`
does. -/
instance instFintype [Fintype X] : Fintype (Trivial G X) := Fintype.ofEquiv X (equiv G X).symm

/-- `PaperLib.GFamilyQuandle.Trivial G X` inherits decidable equality from `X`. -/
instance instDecidableEq [DecidableEq X] : DecidableEq (Trivial G X) := (equiv G X).decidableEq
end Carrier

section GroupInstance
variable {G X : Type*} [Group G]
/-- Canonical trivial $G$-family of quandles structure on `PaperLib.GFamilyQuandle.Trivial G X`
(`act g x y = x`). -/
instance instGFamilyQuandle : GFamilyQuandle G (Trivial G X) where
  act _ x _ := x
  isGFamilyQuandle := isGFamilyQuandle_trivial
end GroupInstance

/-- Evaluation of `PaperLib.GFamilyQuandle.act` on `PaperLib.GFamilyQuandle.Trivial G X`. -/
@[simp, grind =] theorem act_eq {G X : Type*} [inst : Group G] (g : G) (x y : Trivial G X) :
    @GFamilyQuandle.act G inst (Trivial G X) inferInstance g x y = x := rfl
end Trivial
end TrivialFamily

section InvolutoryZMod2
private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- Any involutory quandle `X` (`Rack.IsInvolutory X`) induces a `(Multiplicative (ZMod 2))`-family
of quandles acting trivially at `0` and by `x *^1 y = y ◃ x` at `1`. -/
theorem isGFamilyQuandle_zmod2_of_isInvolutory {X : Type*} [Quandle X]
    (h : _root_.Rack.IsInvolutory X) :
    IsGFamilyQuandle (fun g : Multiplicative (ZMod 2) ↦
      if Multiplicative.toAdd g = 0 then (fun (x _ : X) ↦ x) else (fun x y ↦ Shelf.act y x)) := by
  refine ⟨fun g x ↦ ?_, fun g k x y ↦ ?_, fun x y ↦ by simp, fun g k x y z ↦ ?_⟩
  · by_cases hg : Multiplicative.toAdd g = 0 <;> simp [hg]
  · dsimp only; rw [toAdd_mul]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g) with hg | hg <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd k) with hk | hk <;>
      simp [hg, hk, h10, h11, h y x]
  · dsimp only
    rw [show k⁻¹ * g * k = g by rw [mul_comm k⁻¹ g, mul_assoc, inv_mul_cancel, mul_one]]
    by_cases hg : Multiplicative.toAdd g = 0 <;> by_cases hk : Multiplicative.toAdd k = 0
    · simp [hg, hk]
    · simp [hg, hk]
    · simp [hg, hk]
    · simp only [hg, hk, ↓reduceIte]; exact Shelf.self_distrib
end InvolutoryZMod2

section CyclicFamilies
private lemma perm_zpow_fix {X : Type*} {e : Equiv.Perm X} {x : X} (hx : e x = x) (k : ℤ) :
    (e ^ k) x = x := by
  have hnat : ∀ (d : Equiv.Perm X), d x = x → ∀ m : ℕ, (d ^ m) x = x := fun d hd m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, Equiv.Perm.mul_apply, hd, ih]
  cases k with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat e hx m
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow]; exact hnat e⁻¹ (e.injective (by simp [hx])) (m + 1)

private lemma iterate_shelf_act_distrib {S : Type*} [Shelf S] (j : ℕ) (z u v : S) :
    (Shelf.act z)^[j] (u ◃ v) = ((Shelf.act z)^[j] u) ◃ ((Shelf.act z)^[j] v) := by
  induction j generalizing u v with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, Shelf.self_distrib]

private lemma iterate_shelf_act_conj {S : Type*} [Shelf S] (i j : ℕ) (x y z : S) :
    (Shelf.act z)^[j] ((Shelf.act y)^[i] x) =
      (Shelf.act ((Shelf.act z)^[j] y))^[i] ((Shelf.act z)^[j] x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iterate_shelf_act_distrib, ih]

private lemma iterate_mod_eq_of_iterate_eq_id {X : Type*} {f : X → X} {m : ℕ}
    (hf : f^[m] = id) (k : ℕ) (x : X) : f^[k % m] x = f^[k] x := by
  conv_rhs => rw [← Nat.mod_add_div k m]
  rw [Function.iterate_add_apply, Function.iterate_mul, hf, Function.iterate_id, id_eq]

/-- Every quandle `X` induces a canonical `(Multiplicative ℤ)`-family of quandles via iterated
inner permutations `(g, x, y) ↦ ((Rack.act' y) ^ Multiplicative.toAdd g) x`. -/
theorem isGFamilyQuandle_zpow_act' {X : Type*} [Quandle X] :
    IsGFamilyQuandle (fun (g : Multiplicative ℤ) (x y : X) ↦
      ((_root_.Rack.act' y) ^ Multiplicative.toAdd g) x) := by
  have h_perm : ∀ (u : X) (k : ℤ) (v : X),
      ((_root_.Rack.act' u) ^ k) v = ((_root_.Rack.innerAut u) ^ k) v := by
    intro u k v
    have h1 : _root_.ShelfEquiv.toPermHom X (_root_.Rack.innerAut u) = _root_.Rack.act' u := rfl
    rw [← h1, ← map_zpow, _root_.ShelfEquiv.toPermHom_apply]
  refine ⟨fun g x ↦ perm_zpow_fix (by simp) (Multiplicative.toAdd g),
    fun g h x y ↦ by dsimp only; rw [← Equiv.Perm.mul_apply, ← zpow_add, toAdd_mul, add_comm],
    fun x y ↦ by simp, fun g h x y z ↦ ?_⟩
  dsimp only
  rw [show h⁻¹ * g * h = g by rw [mul_comm h⁻¹ g, mul_assoc, inv_mul_cancel, mul_one]]
  simp only [h_perm]
  set α : X ≃◃ X := (_root_.Rack.innerAut z) ^ Multiplicative.toAdd h
  have hconj : (_root_.Rack.innerAut (α y)) ^ Multiplicative.toAdd g =
      α * (_root_.Rack.innerAut y ^ Multiplicative.toAdd g) * α⁻¹ := by
    rw [← _root_.Rack.conj_innerAut α y]
    exact (_root_.map_zpow (MulAut.conj α) (_root_.Rack.innerAut y) _).symm
  rw [hconj, _root_.ShelfEquiv.mul_apply, _root_.ShelfEquiv.mul_apply,
    _root_.ShelfEquiv.inv_apply_self]

/-- Type wrapper equipping any quandle `X` with the `(Multiplicative ℤ)`-family of quandles
`act g x y = ofVal (((Rack.act' y.val) ^ Multiplicative.toAdd g) x.val)`. -/
@[ext] structure CyclicIntGFamily (X : Type*) where
  /-- Wraps an element of `X` into `PaperLib.GFamilyQuandle.CyclicIntGFamily X`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace CyclicIntGFamily
section Carrier
variable {X : Type*}
/-- Extracting `.val` after `PaperLib.GFamilyQuandle.CyclicIntGFamily.ofVal` recovers `x`. -/
@[simp] theorem val_ofVal (x : X) : (ofVal x).val = x := rfl

/-- Wrapping `x.val` via `PaperLib.GFamilyQuandle.CyclicIntGFamily.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : CyclicIntGFamily X) : ofVal x.val = x := rfl

variable (X) in
/-- Canonical bijection between `PaperLib.GFamilyQuandle.CyclicIntGFamily X` and `X`. -/
@[expose] def equiv : CyclicIntGFamily X ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `PaperLib.GFamilyQuandle.CyclicIntGFamily.equiv X`. -/
@[simp, grind =] theorem equiv_apply (x : CyclicIntGFamily X) : equiv X x = x.val := rfl

/-- Evaluation of `(PaperLib.GFamilyQuandle.CyclicIntGFamily.equiv X).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv X).symm x = ofVal x := rfl

/-- `PaperLib.GFamilyQuandle.CyclicIntGFamily X` is nonempty whenever `X` is nonempty. -/
instance instNonempty [h : Nonempty X] : Nonempty (CyclicIntGFamily X) := h.map ofVal

/-- `PaperLib.GFamilyQuandle.CyclicIntGFamily X` is inhabited whenever `X` is inhabited. -/
instance instInhabited [Inhabited X] : Inhabited (CyclicIntGFamily X) := ⟨ofVal default⟩

/-- `PaperLib.GFamilyQuandle.CyclicIntGFamily X` is a subsingleton whenever `X` is. -/
instance instSubsingleton [Subsingleton X] : Subsingleton (CyclicIntGFamily X) :=
  (equiv X).injective.subsingleton

/-- `PaperLib.GFamilyQuandle.CyclicIntGFamily X` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (CyclicIntGFamily X) :=
  (equiv X).symm.injective.nontrivial

/-- `PaperLib.GFamilyQuandle.CyclicIntGFamily X` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (CyclicIntGFamily X) := Finite.of_equiv X (equiv X).symm

/-- `PaperLib.GFamilyQuandle.CyclicIntGFamily X` carries a canonical `Fintype` structure whenever
`X` does. -/
instance instFintype [Fintype X] : Fintype (CyclicIntGFamily X) := Fintype.ofEquiv X (equiv X).symm

/-- `PaperLib.GFamilyQuandle.CyclicIntGFamily X` inherits decidable equality from `X`. -/
instance instDecidableEq [DecidableEq X] : DecidableEq (CyclicIntGFamily X) := (equiv X).decidableEq
end Carrier

section QuandleInstance
variable {X : Type*} [Quandle X]
/-- Canonical `(Multiplicative ℤ)`-family of quandles instance on
`PaperLib.GFamilyQuandle.CyclicIntGFamily X`. -/
instance instGFamilyQuandle : GFamilyQuandle (Multiplicative ℤ) (CyclicIntGFamily X) where
  act g x y := ofVal (((_root_.Rack.act' y.val) ^ Multiplicative.toAdd g) x.val)
  isGFamilyQuandle :=
    ⟨fun g x ↦ CyclicIntGFamily.ext (isGFamilyQuandle_zpow_act'.1 g x.val),
     fun g h x y ↦ CyclicIntGFamily.ext (isGFamilyQuandle_zpow_act'.2.1 g h x.val y.val),
     fun x y ↦ CyclicIntGFamily.ext (isGFamilyQuandle_zpow_act'.2.2.1 x.val y.val),
     fun g h x y z ↦
       CyclicIntGFamily.ext (isGFamilyQuandle_zpow_act'.2.2.2 g h x.val y.val z.val)⟩

/-- Evaluation of `PaperLib.GFamilyQuandle.act` on
`PaperLib.GFamilyQuandle.CyclicIntGFamily X`. -/
@[simp, grind =] theorem act_eq (g : Multiplicative ℤ) (x y : CyclicIntGFamily X) :
    GFamilyQuandle.act g x y =
      ofVal (((_root_.Rack.act' y.val) ^ Multiplicative.toAdd g) x.val) := rfl
end QuandleInstance
end CyclicIntGFamily

/-- If `d ≥ 1` and every elementary inner action `Shelf.act y` on a quandle `X` satisfies
`(Shelf.act y)^[d] = id`, then `(g, x, y) ↦ (Shelf.act y)^[(Multiplicative.toAdd g).val] x` equips
`X` with a `(Multiplicative (ZMod d))`-family of quandles. -/
theorem isGFamilyQuandle_zmod_of_iterate_act_eq {X : Type*} [Quandle X] {d : ℕ}
    (hd : 1 ≤ d) (h : ∀ y : X, (Shelf.act y)^[d] = id) :
    IsGFamilyQuandle (fun (g : Multiplicative (ZMod d)) (x y : X) ↦
      (Shelf.act y)^[(Multiplicative.toAdd g).val] x) := by
  have hm : NeZero d := ⟨Nat.ne_of_gt hd⟩
  refine ⟨fun g x ↦ Function.iterate_fixed (by simp) _,
    fun g k x y ↦ ?_, fun x y ↦ by simp [toAdd_one], fun g k x y z ↦ ?_⟩
  · dsimp only
    rw [← Function.iterate_add_apply, add_comm, toAdd_mul, ZMod.val_add,
      iterate_mod_eq_of_iterate_eq_id (h y)]
  · dsimp only
    rw [show k⁻¹ * g * k = g by rw [mul_comm k⁻¹ g, mul_assoc, inv_mul_cancel, mul_one],
      iterate_shelf_act_conj]

/-- Every cyclic-type quandle `X` (`PaperLib.Rack.IsCyclicType X n`) induces a canonical
`(Multiplicative (ZMod (n - 1)))`-family of quandles via
`(g, x, y) ↦ (Shelf.act y)^[(Multiplicative.toAdd g).val] x`. -/
theorem isGFamilyQuandle_zmod_of_isCyclicType {X : Type*} [Quandle X] {n : ℕ}
    (h : Rack.IsCyclicType X n) :
    IsGFamilyQuandle (fun (g : Multiplicative (ZMod (n - 1))) (x y : X) ↦
      (Shelf.act y)^[(Multiplicative.toAdd g).val] x) :=
  isGFamilyQuandle_zmod_of_iterate_act_eq h.sub_one_pos h.iterate_act_eq_id

/-- Type wrapper equipping a cyclic-type quandle `X` of parameter `n` with the canonical
`(Multiplicative (ZMod (n - 1)))`-family of quandles. -/
@[ext] structure CyclicZModGFamily (X : Type*) (n : ℕ) where
  /-- Wraps an element of `X` into `PaperLib.GFamilyQuandle.CyclicZModGFamily X n`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace CyclicZModGFamily
section Carrier
variable {X : Type*} {n : ℕ}
/-- Extracting `.val` after `PaperLib.GFamilyQuandle.CyclicZModGFamily.ofVal` recovers `x`. -/
@[simp] theorem val_ofVal (x : X) : (ofVal (n := n) x).val = x := rfl

/-- Wrapping `x.val` via `PaperLib.GFamilyQuandle.CyclicZModGFamily.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : CyclicZModGFamily X n) : ofVal x.val = x := rfl

variable (X n) in
/-- Canonical bijection between `PaperLib.GFamilyQuandle.CyclicZModGFamily X n` and `X`. -/
@[expose] def equiv : CyclicZModGFamily X n ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `PaperLib.GFamilyQuandle.CyclicZModGFamily.equiv X n`. -/
@[simp, grind =] theorem equiv_apply (x : CyclicZModGFamily X n) : equiv X n x = x.val := rfl

/-- Evaluation of `(PaperLib.GFamilyQuandle.CyclicZModGFamily.equiv X n).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv X n).symm x = ofVal x := rfl

/-- `PaperLib.GFamilyQuandle.CyclicZModGFamily X n` is nonempty whenever `X` is nonempty. -/
instance instNonempty [h : Nonempty X] : Nonempty (CyclicZModGFamily X n) := h.map ofVal

/-- `PaperLib.GFamilyQuandle.CyclicZModGFamily X n` is inhabited whenever `X` is inhabited. -/
instance instInhabited [Inhabited X] : Inhabited (CyclicZModGFamily X n) := ⟨ofVal default⟩

/-- `PaperLib.GFamilyQuandle.CyclicZModGFamily X n` is a subsingleton whenever `X` is. -/
instance instSubsingleton [Subsingleton X] : Subsingleton (CyclicZModGFamily X n) :=
  (equiv X n).injective.subsingleton

/-- `PaperLib.GFamilyQuandle.CyclicZModGFamily X n` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (CyclicZModGFamily X n) :=
  (equiv X n).symm.injective.nontrivial

/-- `PaperLib.GFamilyQuandle.CyclicZModGFamily X n` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (CyclicZModGFamily X n) :=
  Finite.of_equiv X (equiv X n).symm

/-- `PaperLib.GFamilyQuandle.CyclicZModGFamily X n` carries a canonical `Fintype` structure
whenever `X` does. -/
instance instFintype [Fintype X] : Fintype (CyclicZModGFamily X n) :=
  Fintype.ofEquiv X (equiv X n).symm

/-- `PaperLib.GFamilyQuandle.CyclicZModGFamily X n` inherits decidable equality from `X`. -/
instance instDecidableEq [DecidableEq X] : DecidableEq (CyclicZModGFamily X n) :=
  (equiv X n).decidableEq
end Carrier

section QuandleInstance
variable {X : Type*} {n : ℕ} [Quandle X]
/-- Explicit constructor equipping `PaperLib.GFamilyQuandle.CyclicZModGFamily X n` with a
`(Multiplicative (ZMod (n - 1)))`-family of quandles from a proof
`PaperLib.Rack.IsCyclicType X n`. -/
@[expose, instance_reducible]
def gFamilyQuandleOfIsCyclicType (h : Rack.IsCyclicType X n) :
    GFamilyQuandle (Multiplicative (ZMod (n - 1))) (CyclicZModGFamily X n) where
  act g x y := ofVal ((Shelf.act y.val)^[(Multiplicative.toAdd g).val] x.val)
  isGFamilyQuandle :=
    let raw := isGFamilyQuandle_zmod_of_isCyclicType h
    ⟨fun g x ↦ CyclicZModGFamily.ext (raw.1 g x.val),
     fun g k x y ↦ CyclicZModGFamily.ext (raw.2.1 g k x.val y.val),
     fun x y ↦ CyclicZModGFamily.ext (raw.2.2.1 x.val y.val),
     fun g k x y z ↦ CyclicZModGFamily.ext (raw.2.2.2 g k x.val y.val z.val)⟩

/-- Canonical `(Multiplicative (ZMod (n - 1)))`-family of quandles instance on
`PaperLib.GFamilyQuandle.CyclicZModGFamily X n` whenever
`[PaperLib.Quandle.CyclicType X n]`. -/
instance instGFamilyQuandle [Quandle.CyclicType X n] :
    GFamilyQuandle (Multiplicative (ZMod (n - 1))) (CyclicZModGFamily X n) :=
  gFamilyQuandleOfIsCyclicType Quandle.CyclicType.isCyclicType

/-- Evaluation of `PaperLib.GFamilyQuandle.act` on
`PaperLib.GFamilyQuandle.CyclicZModGFamily X n`. -/
@[simp, grind =] theorem act_eq [Quandle.CyclicType X n]
    (g : Multiplicative (ZMod (n - 1))) (x y : CyclicZModGFamily X n) :
    GFamilyQuandle.act g x y = ofVal ((Shelf.act y.val)^[(Multiplicative.toAdd g).val] x.val) := rfl
end QuandleInstance
end CyclicZModGFamily
end CyclicFamilies

/-! ### Associated Quandle on $G \times X$ -/

/-- Carrier of the **associated quandle** on $G \times X$ induced by a $G$-family of quandles `X`,
with right operation $(g, x) * (h, y) = (h^{-1}gh,\; x *^h y)$. -/
@[ext] structure AssociatedQuandle (G : Type*) (X : Type*) where
  /-- Constructs a pair `(grp, elem)` in `PaperLib.GFamilyQuandle.AssociatedQuandle G X`. -/
  mk ::
  /-- Group coordinate in `G`. -/
  grp : G
  /-- Carrier coordinate in `X`. -/
  elem : X

namespace AssociatedQuandle
section Carrier
variable {G X : Type*}
variable (G X) in
/-- Canonical coordinate equivalence between `PaperLib.GFamilyQuandle.AssociatedQuandle G X` and
`G × X`. -/
@[expose] def equivProd : AssociatedQuandle G X ≃ G × X :=
  ⟨fun p ↦ (p.grp, p.elem), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `PaperLib.GFamilyQuandle.AssociatedQuandle.equivProd G X`. -/
@[simp, grind =] theorem equivProd_apply (p : AssociatedQuandle G X) :
    equivProd G X p = (p.grp, p.elem) := rfl

/-- Evaluation of `(PaperLib.GFamilyQuandle.AssociatedQuandle.equivProd G X).symm`. -/
@[simp, grind =] theorem equivProd_symm_apply (p : G × X) :
    (equivProd G X).symm p = ⟨p.1, p.2⟩ := rfl

/-- `PaperLib.GFamilyQuandle.AssociatedQuandle G X` is nonempty whenever `G` and `X` are
nonempty. -/
instance instNonempty [hg : Nonempty G] [hx : Nonempty X] : Nonempty (AssociatedQuandle G X) :=
  hg.elim fun g ↦ hx.elim fun x ↦ ⟨⟨g, x⟩⟩

/-- `PaperLib.GFamilyQuandle.AssociatedQuandle G X` is inhabited by `⟨1, default⟩` when
`[One G] [Inhabited X]`. -/
instance instInhabited [One G] [Inhabited X] : Inhabited (AssociatedQuandle G X) := ⟨⟨1, default⟩⟩

/-- `PaperLib.GFamilyQuandle.AssociatedQuandle G X` is a subsingleton whenever `G` and `X` are
subsingletons. -/
instance instSubsingleton [Subsingleton G] [Subsingleton X] :
    Subsingleton (AssociatedQuandle G X) := (equivProd G X).injective.subsingleton

/-- `PaperLib.GFamilyQuandle.AssociatedQuandle G X` is nontrivial whenever `G × X` is
nontrivial. -/
instance instNontrivial [Nontrivial (G × X)] : Nontrivial (AssociatedQuandle G X) :=
  (equivProd G X).symm.injective.nontrivial

/-- `PaperLib.GFamilyQuandle.AssociatedQuandle G X` is finite whenever `G` and `X` are finite. -/
instance instFinite [Finite G] [Finite X] : Finite (AssociatedQuandle G X) :=
  Finite.of_equiv (G × X) (equivProd G X).symm

/-- `PaperLib.GFamilyQuandle.AssociatedQuandle G X` carries a canonical `Fintype` structure whenever
`G` and `X` do. -/
instance instFintype [Fintype G] [Fintype X] : Fintype (AssociatedQuandle G X) :=
  Fintype.ofEquiv (G × X) (equivProd G X).symm

/-- `PaperLib.GFamilyQuandle.AssociatedQuandle G X` inherits decidable equality from `G` and
`X`. -/
instance instDecidableEq [DecidableEq G] [DecidableEq X] : DecidableEq (AssociatedQuandle G X) :=
  (equivProd G X).decidableEq
end Carrier

section QuandleStructure
variable {G X Y Z : Type*} [Group G]
  [GFamilyQuandle G X] [GFamilyQuandle G Y] [GFamilyQuandle G Z]

/-- Right binary operation `(p, q) ↦ ⟨q.grp⁻¹ * p.grp * q.grp, act q.grp p.elem q.elem⟩` on
`PaperLib.GFamilyQuandle.AssociatedQuandle G X`. -/
@[expose] def rightOp (p q : AssociatedQuandle G X) : AssociatedQuandle G X :=
  ⟨q.grp⁻¹ * p.grp * q.grp, GFamilyQuandle.act q.grp p.elem q.elem⟩

/-- Definitional unfolding of `PaperLib.GFamilyQuandle.AssociatedQuandle.rightOp`. -/
theorem rightOp_def (p q : AssociatedQuandle G X) :
    rightOp p q = ⟨q.grp⁻¹ * p.grp * q.grp, GFamilyQuandle.act q.grp p.elem q.elem⟩ := rfl

/-- Group coordinate of `PaperLib.GFamilyQuandle.AssociatedQuandle.rightOp p q`. -/
@[simp, grind =] theorem grp_rightOp (p q : AssociatedQuandle G X) :
    (rightOp p q).grp = q.grp⁻¹ * p.grp * q.grp := rfl

/-- Carrier coordinate of `PaperLib.GFamilyQuandle.AssociatedQuandle.rightOp p q`. -/
@[simp, grind =] theorem elem_rightOp (p q : AssociatedQuandle G X) :
    (rightOp p q).elem = GFamilyQuandle.act q.grp p.elem q.elem := rfl

/-- Canonical quandle structure on `PaperLib.GFamilyQuandle.AssociatedQuandle G X` with
`q ◃ p = rightOp p q` and `q ◃⁻¹ p = ⟨q.grp * p.grp * q.grp⁻¹, act q.grp⁻¹ p.elem q.elem⟩`. -/
instance instQuandle : Quandle (AssociatedQuandle G X) where
  act q p := rightOp p q
  invAct q p := ⟨q.grp * p.grp * q.grp⁻¹, GFamilyQuandle.act q.grp⁻¹ p.elem q.elem⟩
  self_distrib {r q p} := AssociatedQuandle.ext
    (by dsimp [rightOp]; group)
    (by dsimp [rightOp]; exact right_distrib q.grp r.grp p.elem q.elem r.elem)
  left_inv q p := AssociatedQuandle.ext (by dsimp [rightOp]; group) (by simp [rightOp])
  right_inv q p := AssociatedQuandle.ext (by dsimp [rightOp]; group) (by simp [rightOp])
  fix {p} := AssociatedQuandle.ext (by dsimp [rightOp]; group) (by simp [rightOp])

/-- Forward quandle operation on `PaperLib.GFamilyQuandle.AssociatedQuandle G X` equals
`PaperLib.GFamilyQuandle.AssociatedQuandle.rightOp p q`. -/
theorem act_eq_rightOp (q p : AssociatedQuandle G X) : q ◃ p = rightOp p q := rfl

/-- Forward quandle operation on `PaperLib.GFamilyQuandle.AssociatedQuandle G X`. -/
@[simp, grind =] theorem act_eq (q p : AssociatedQuandle G X) :
    q ◃ p = ⟨q.grp⁻¹ * p.grp * q.grp, GFamilyQuandle.act q.grp p.elem q.elem⟩ := rfl

/-- Inverse quandle operation on `PaperLib.GFamilyQuandle.AssociatedQuandle G X`. -/
@[simp, grind =] theorem invAct_eq (q p : AssociatedQuandle G X) :
    q ◃⁻¹ p = ⟨q.grp * p.grp * q.grp⁻¹, GFamilyQuandle.act q.grp⁻¹ p.elem q.elem⟩ := rfl

/-- Functorial action of `PaperLib.GFamilyQuandle.AssociatedQuandle G` on a $G$-family quandle
homomorphism `f : X → Y`. -/
@[expose] def mapHom (f : GFamilyQuandleHom G X Y) :
    AssociatedQuandle G X →◃ AssociatedQuandle G Y :=
  ⟨fun p ↦ ⟨p.grp, f p.elem⟩, by intro q p; ext <;> simp⟩

/-- Evaluation of `PaperLib.GFamilyQuandle.AssociatedQuandle.mapHom f`. -/
@[simp, grind =] theorem mapHom_apply (f : GFamilyQuandleHom G X Y) (p : AssociatedQuandle G X) :
    mapHom f p = ⟨p.grp, f p.elem⟩ := rfl

/-- `PaperLib.GFamilyQuandle.AssociatedQuandle.mapHom` preserves identity homomorphisms. -/
@[simp] theorem mapHom_id :
    mapHom (GFamilyQuandleHom.id G X) = ShelfHom.id (AssociatedQuandle G X) := by ext <;> rfl

/-- `PaperLib.GFamilyQuandle.AssociatedQuandle.mapHom` preserves composition of homomorphisms. -/
theorem mapHom_comp (g : GFamilyQuandleHom G Y Z) (f : GFamilyQuandleHom G X Y) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) := by ext <;> rfl

/-- Functorial action of `PaperLib.GFamilyQuandle.AssociatedQuandle G` on a $G$-family quandle
isomorphism `e : X ≃ Y`. -/
@[expose] def mapEquiv (e : GFamilyQuandleEquiv G X Y) :
    AssociatedQuandle G X ≃◃ AssociatedQuandle G Y :=
  { (equivProd G X).trans ((Equiv.refl G).prodCongr e.toEquiv |>.trans (equivProd G Y).symm) with
    map_act' := by intro q p; ext <;> simp }

/-- Evaluation of `PaperLib.GFamilyQuandle.AssociatedQuandle.mapEquiv e`. -/
@[simp, grind =] theorem mapEquiv_apply (e : GFamilyQuandleEquiv G X Y)
    (p : AssociatedQuandle G X) : mapEquiv e p = ⟨p.grp, e p.elem⟩ := rfl

/-- Evaluation of `(PaperLib.GFamilyQuandle.AssociatedQuandle.mapEquiv e).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (e : GFamilyQuandleEquiv G X Y)
    (q : AssociatedQuandle G Y) : (mapEquiv e).symm q = ⟨q.grp, e.symm q.elem⟩ := rfl
end QuandleStructure
end AssociatedQuandle

/-! ### Concrete `[Nontrivial]` Non-Triviality Witnesses -/

section Witnesses
/-- The associated quandle on `Equiv.Perm (Fin 3)` and the trivial family on `Fin 2` is a finite
`[Nontrivial]` non-trivial quandle (group conjugation in `S₃` acts non-trivially). -/
theorem not_isTrivial_associatedQuandle_perm_fin3 :
    Nontrivial (AssociatedQuandle (Equiv.Perm (Fin 3)) (Trivial (Equiv.Perm (Fin 3)) (Fin 2))) ∧
      ¬ Shelf.IsTrivial
          (AssociatedQuandle (Equiv.Perm (Fin 3)) (Trivial (Equiv.Perm (Fin 3)) (Fin 2))) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hστ := congrArg AssociatedQuandle.grp
    (h ⟨Equiv.swap 1 2, Trivial.ofVal 0⟩ ⟨Equiv.swap 0 1, Trivial.ofVal 0⟩)
  have h0 := Equiv.Perm.ext_iff.mp hστ 0
  revert h0; decide

/-- The associated quandle of the cyclic-type `(Multiplicative (ZMod 2))`-family on
`Quandle.Dihedral 3` is a finite `[Nontrivial]` non-trivial quandle whose group coordinate is
abelian while its fiber action is non-trivial. -/
theorem not_isTrivial_associatedQuandle_dihedral_three :
    Nontrivial
        (AssociatedQuandle (Multiplicative (ZMod (3 - 1)))
          (CyclicZModGFamily (_root_.Quandle.Dihedral 3) 3)) ∧
      ¬ Shelf.IsTrivial
          (AssociatedQuandle (Multiplicative (ZMod (3 - 1)))
            (CyclicZModGFamily (_root_.Quandle.Dihedral 3) 3)) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  let p : AssociatedQuandle (Multiplicative (ZMod (3 - 1)))
      (CyclicZModGFamily (_root_.Quandle.Dihedral 3) 3) :=
    ⟨1, CyclicZModGFamily.ofVal (_root_.Quandle.Dihedral.ofZMod 0)⟩
  let q : AssociatedQuandle (Multiplicative (ZMod (3 - 1)))
      (CyclicZModGFamily (_root_.Quandle.Dihedral 3) 3) :=
    ⟨Multiplicative.ofAdd 1, CyclicZModGFamily.ofVal (_root_.Quandle.Dihedral.ofZMod 1)⟩
  have hpq := congrArg (fun u ↦ _root_.Quandle.Dihedral.toZMod u.elem.val) (h q p)
  simp only [AssociatedQuandle.act_eq, CyclicZModGFamily.act_eq, CyclicZModGFamily.val_ofVal,
    toAdd_ofAdd, p, q] at hpq
  change _root_.Quandle.Dihedral.toZMod
      ((Shelf.act (_root_.Quandle.Dihedral.ofZMod 1 : _root_.Quandle.Dihedral 3))^[
          (1 : ZMod 2).val]
        (_root_.Quandle.Dihedral.ofZMod 0)) = 0 at hpq
  have hval : (1 : ZMod 2).val = 1 := rfl
  rw [hval, Function.iterate_one, _root_.Quandle.Dihedral.toZMod_act,
    _root_.Quandle.Dihedral.toZMod_ofZMod] at hpq
  exact absurd hpq (by decide)
end Witnesses
end GFamilyQuandle

end PaperLib
