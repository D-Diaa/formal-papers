module

public import PaperLib.Logic.Propositional.BasicLogic.Defs
public import PaperLib.Logic.NonClassical.MVAlgebra
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Ideal

import Mathlib.Algebra.Group.Ext

/-!
# Bosbach–Büchi–Owens Hoops, Residuation Calculus, Canonical Models, and Morphisms

This module develops Bosbach–Büchi–Owens hoops (`PaperLib.Hoop`): commutative residuated monoids
equipped with their compatible natural inf-semilattice order `x ≤ y ↔ 1 = x ⇝ y`, top `⊤ = 1`, and
divisibility meet `x ⊓ y = x * (x ⇝ y)`, without assuming `⊥`, binary joins, or prelinearity.

## Main definitions

- `PaperLib.Hoop`, `PaperLib.Hoop.ofEquationalAxioms`, `PaperLib.Hoop.IsNaturallyOrdered`,
  `PaperLib.Hoop.ofNaturallyOrdered`: hoop typeclass and equational / natural-order constructors.
- `PaperLib.Hoop.principalDownset`, `PaperLib.Hoop.principalDownsetIdeal`,
  `PaperLib.Hoop.IsIdempotent`, `PaperLib.Hoop.idempotents`: principal downsets and idempotents.
- `PaperLib.Hoop.toDistribLatticeOfSup`, `PaperLib.Hoop.toDistribLattice`,
  `PaperLib.Hoop.finiteOrderBot`, `PaperLib.Hoop.finiteDistribLattice`: distributive lattice and
  finite-hoop structures.
- `PaperLib.PUnit.instHoop`, `PaperLib.Bool.instHoop`, `PaperLib.Prod.instHoop`,
  `PaperLib.Pi.instHoop`, `PaperLib.ULift.instHoop`, `PaperLib.HeytingAlgebra.toHoop`,
  `PaperLib.BLAlgebra.toHoop`, `PaperLib.MVAlgebra.AsHoop`, `PaperLib.NonposIntHoop`: canonical
  hoop instances and bridges.
- `PaperLib.HoopHom`, `PaperLib.HoopHom.mk'`, `PaperLib.HoopEquiv`,
  `PaperLib.HoopEquiv.ofBijective`: bundled hoop homomorphisms and isomorphisms.

## Main results

- `PaperLib.Hoop.ext_inst`, `PaperLib.Hoop.isNaturallyOrdered`, `PaperLib.Hoop.le_iff_exists_mul`,
  `PaperLib.Hoop.mul_le_iff_le_imp`, `PaperLib.Hoop.galoisConnection_mul_imp`.
- `PaperLib.Hoop.imp_inf`, `PaperLib.Hoop.isLUB_mul`, `PaperLib.Hoop.mul_sup_of_isLUB`,
  `PaperLib.Hoop.imp_of_isLUB`, `PaperLib.Hoop.mul_inf`, `PaperLib.Hoop.inf_mul`,
  `PaperLib.Hoop.inf_sup_left_of_isLUB`, `PaperLib.Hoop.mul_eq_inf_of_mem_idempotents`.
- `PaperLib.Hoop.idempotents_nonposIntHoop`, `PaperLib.not_exists_bot_nonposIntHoop`.

## References

- B. Bosbach, *Komplementäre Halbgruppen. Axiomatik und Arithmetik*, Fundamenta Mathematicae 64
  (1969), 257–287, DOI `10.4064/fm-64-3-257-287`.
- W. J. Blok and I. M. A. Ferreirim, *On the structure of hoops*, Algebra Universalis 43 (2000),
  233–257, DOI `10.1007/s000120050156`.
- N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Elsevier, Amsterdam, 2007, DOI `10.1016/s0049-237x(07)x8002-9`.
-/

public section

namespace PaperLib

/-! ### Core `Hoop` Typeclass, Scoped Notation, and Instance Extensionality -/

/-- A *hoop* `(A, *, ⇝, 1)` is a commutative monoid equipped with a residuation operation `imp`
(`x ⇝ y`) satisfying reflexivity `(H1)`, currying `(H2)`, and divisibility symmetry `(H3)`,
together with its compatible natural inf-semilattice order `x ≤ y ↔ 1 = x ⇝ y`, top `⊤ = 1`, and
divisibility meet `x ⊓ y = x * (x ⇝ y)`. -/
class Hoop (A : Type*) where
  /-- Underlying `CommMonoid` structure. -/
  toCommMonoid : CommMonoid A := by infer_instance
  /-- Underlying `SemilatticeInf` structure. -/
  toSemilatticeInf : SemilatticeInf A := by infer_instance
  /-- Underlying `OrderTop` structure. -/
  toOrderTop : @OrderTop A toSemilatticeInf.toPartialOrder.toLE := by infer_instance
  /-- Hoop residuation / implication `x ⇝ y`. -/
  imp : A → A → A
  /-- Reflexivity (H1): `x ⇝ x = 1`. -/
  imp_self (x : A) :
    imp x x = @OfNat.ofNat A (nat_lit 1) (@One.toOfNat1 A toCommMonoid.toMonoid.toOne)
  /-- Residuation currying (H2): `(x * y) ⇝ z = x ⇝ (y ⇝ z)`. -/
  mul_imp (x y z : A) :
    imp (@HMul.hMul A A A (@instHMul A toCommMonoid.toMul) x y) z = imp x (imp y z)
  /-- Divisibility symmetry (H3): `x * (x ⇝ y) = y * (y ⇝ x)`. -/
  mul_imp_comm (x y : A) :
    @HMul.hMul A A A (@instHMul A toCommMonoid.toMul) x (imp x y) =
      @HMul.hMul A A A (@instHMul A toCommMonoid.toMul) y (imp y x)
  /-- Natural order compatibility: `x ≤ y ↔ 1 = imp x y`. -/
  le_iff_eq_imp (x y : A) :
    @LE.le A toSemilatticeInf.toPartialOrder.toLE x y ↔
      @OfNat.ofNat A (nat_lit 1) (@One.toOfNat1 A toCommMonoid.toMonoid.toOne) = imp x y
  /-- Top compatibility: `⊤ = 1`. -/
  top_eq_one :
    @Top.top A toOrderTop.toTop =
      @OfNat.ofNat A (nat_lit 1) (@One.toOfNat1 A toCommMonoid.toMonoid.toOne)
  /-- Infimum / divisibility compatibility: `x ⊓ y = x * imp x y`. -/
  inf_eq_mul_imp (x y : A) :
    @Min.min A toSemilatticeInf.toMin x y =
      @HMul.hMul A A A (@instHMul A toCommMonoid.toMul) x (imp x y)

/-- Underlying `CommMonoid` of a `Hoop` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instCommMonoidOfHoop {A : Type*} [h : Hoop A] :
    CommMonoid A :=
  h.toCommMonoid

/-- Underlying `SemilatticeInf` of a `Hoop` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instSemilatticeInfOfHoop {A : Type*} [h : Hoop A] :
    SemilatticeInf A :=
  h.toSemilatticeInf

/-- Underlying `OrderTop` of a `Hoop` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instOrderTopOfHoop {A : Type*} [h : Hoop A] :
    OrderTop A :=
  h.toOrderTop

attribute [simp, grind =] Hoop.imp_self

namespace Hoop

/-- Scoped infix notation `x ⇝ y` for hoop residuation `Hoop.imp x y`. -/
scoped infixr:60 " ⇝ " => Hoop.imp

/-- Underlying `PartialOrder` of a `Hoop`. -/
@[expose, instance_reducible] def toPartialOrder {A : Type*} (h : Hoop A) : PartialOrder A :=
  h.toSemilatticeInf.toPartialOrder

/-- Two `Hoop` structures on the same carrier `A` are equal whenever they have the same
multiplication `*` and residuation `imp`. -/
@[ext] theorem ext_inst {A : Type*} {H₁ H₂ : Hoop A}
    (hmul : ∀ x y : A, H₁.toCommMonoid.mul x y = H₂.toCommMonoid.mul x y)
    (himp : ∀ x y : A, H₁.imp x y = H₂.imp x y) : H₁ = H₂ := by
  have hmon : H₁.toCommMonoid = H₂.toCommMonoid :=
    CommMonoid.ext (funext fun x ↦ funext fun y ↦ hmul x y)
  cases H₁ with | @mk mon₁ semi₁ top₁ imp₁ _ _ _ hle₁ _ _ =>
  cases H₂ with | @mk mon₂ semi₂ top₂ imp₂ _ _ _ hle₂ _ _ =>
  dsimp only at hmon himp; subst hmon
  have hsemi : semi₁ = semi₂ := SemilatticeInf.ext fun x y ↦ by rw [hle₁ x y, hle₂ x y, himp x y]
  subst hsemi
  let _ := semi₁.toPartialOrder
  cases Subsingleton.elim top₁ top₂
  have himp' : imp₁ = imp₂ := funext fun x ↦ funext fun y ↦ himp x y
  subst himp'; rfl

/-! ### Equational `<2, 2, 0>` Constructor and Naturally Ordered Commutative Monoids -/

section Constructors
/-- Construct a `Hoop A` purely from a `CommMonoid A` and `imp : A → A → A` satisfying
`(H1)`–`(H3)`, deriving `x ≤ y ↔ 1 = imp x y`, `⊤ = 1`, and `x ⊓ y = x * imp x y`. -/
@[expose, instance_reducible]
def ofEquationalAxioms {A : Type*} [CommMonoid A] (imp : A → A → A) (hH1 : ∀ x, imp x x = 1)
    (hH2 : ∀ x y z, imp (x * y) z = imp x (imp y z))
    (hH3 : ∀ x y, x * imp x y = y * imp y x) : Hoop A :=
  have hmul_imp_self : ∀ a b : A, imp (a * imp a b) b = 1 := fun a b ↦ by
    rw [mul_comm a (imp a b), hH2, hH1]
  have hone_imp_self : ∀ z : A, imp (imp 1 z) z = 1 := fun z ↦ by
    simpa only [one_mul] using hmul_imp_self 1 z
  have hself_one_imp : ∀ z : A, imp z (imp 1 z) = 1 := fun z ↦ by rw [← hH2 z 1 z, mul_one, hH1]
  have hone_imp : ∀ z : A, imp 1 z = z := fun z ↦ by
    calc
      imp 1 z = imp 1 z * imp (imp 1 z) z := by rw [hone_imp_self z, mul_one]
      _ = z * imp z (imp 1 z) := hH3 (imp 1 z) z
      _ = z := by rw [hself_one_imp z, mul_one]
  have himp_one : ∀ x : A, imp x 1 = 1 := fun x ↦ by
    have hx : imp x 1 * x = x := by rw [mul_comm, ← hH3 1 x, one_mul, hone_imp]
    calc
      imp x 1 = imp (imp x 1 * x) 1 := by rw [hx]
      _ = imp (imp x 1) (imp x 1) := hH2 (imp x 1) x 1
      _ = 1 := hH1 (imp x 1)
  have hmul_le : ∀ z c : A, 1 = imp (z * c) z := fun z c ↦ by
    rw [mul_comm z c, hH2, hH1, himp_one]
  have hdiv_of_le : ∀ {x y : A}, 1 = imp x y → y * imp y x = x := fun {x y} hxy ↦ by
    rw [← hH3 x y, ← hxy, mul_one]
  have hmono_left : ∀ (c : A) {x y : A}, 1 = imp x y → 1 = imp (c * x) (c * y) :=
    fun c {x y} hxy ↦ by rw [← hdiv_of_le hxy, ← mul_assoc c y (imp y x)]; exact hmul_le _ _
  let semi : SemilatticeInf A :=
    { le x y := 1 = imp x y, le_refl x := (hH1 x).symm
      le_trans x y z hxy hyz := by
        have hx : x = z * (imp z y * imp y x) := ((hdiv_of_le hxy).symm.trans
          (congrArg (· * imp y x) (hdiv_of_le hyz).symm)).trans (mul_assoc _ _ _)
        rw [hx]; exact hmul_le z (imp z y * imp y x)
      le_antisymm x y hxy hyx := by rw [← hdiv_of_le hxy, ← hyx, mul_one]
      inf x y := x * imp x y, inf_le_left x y := hmul_le x (imp x y)
      inf_le_right x y := hH3 x y ▸ hmul_le y (imp y x)
      le_inf z x y hzx hzy := by
        have hzx_eq : x * imp x z = z := hdiv_of_le hzx
        exact hzx_eq ▸ hmono_left x (by rwa [← hH2, mul_comm, hzx_eq]) }
  { toSemilatticeInf := semi
    toOrderTop := { top := 1, le_top x := (himp_one x).symm }
    imp := imp, imp_self := hH1, mul_imp := hH2
    mul_imp_comm := hH3, le_iff_eq_imp _ _ := Iff.rfl, top_eq_one := rfl
    inf_eq_mul_imp _ _ := rfl }

/-- A partially ordered commutative monoid `(A, *, 1, ≤)` is *naturally ordered* if
`a ≤ b ↔ ∃ c, b * c = a`. -/
@[expose] def IsNaturallyOrdered (A : Type*) [CommMonoid A] [PartialOrder A] : Prop :=
  ∀ a b : A, a ≤ b ↔ ∃ c : A, b * c = a

/-- Definitional expansion of `Hoop.IsNaturallyOrdered`. -/
theorem isNaturallyOrdered_def (A : Type*) [CommMonoid A] [PartialOrder A] :
    IsNaturallyOrdered A = (∀ a b : A, a ≤ b ↔ ∃ c : A, b * c = a) := rfl

@[grind =] theorem isNaturallyOrdered_iff {A : Type*} [CommMonoid A] [PartialOrder A] :
    IsNaturallyOrdered A ↔ ∀ a b : A, a ≤ b ↔ ∃ c : A, b * c = a := Iff.rfl

/-- Construct a `Hoop A` from a naturally ordered commutative monoid equipped with a residual `imp`
satisfying `a * b ≤ c ↔ a ≤ imp b c`, preserving `CommMonoid A` and `PartialOrder A`
definitionally. -/
@[expose, instance_reducible]
def ofNaturallyOrdered {A : Type*} [CommMonoid A] [PartialOrder A] (hNat : IsNaturallyOrdered A)
    (imp : A → A → A) (hAdj : ∀ a b c : A, a * b ≤ c ↔ a ≤ imp b c) : Hoop A :=
  have hle_one : ∀ a : A, a ≤ 1 := fun a ↦ (hNat a 1).mpr ⟨a, one_mul a⟩
  have hmul_le_left : ∀ x y : A, x * y ≤ x := fun x y ↦ (hNat (x * y) x).mpr ⟨y, rfl⟩
  have hmono_left : ∀ (x : A) {y z : A}, y ≤ z → x * y ≤ x * z := fun x {y z} hyz ↦ by
    obtain ⟨c, rfl⟩ := (hNat y z).mp hyz; exact (hNat _ _).mpr ⟨c, mul_assoc x z c⟩
  have hle_imp : ∀ x y : A, x ≤ y ↔ 1 = imp x y := fun x y ↦ by
    have h1 : x ≤ y ↔ 1 ≤ imp x y := by rw [← hAdj 1 x y, one_mul]
    exact h1.trans ⟨fun h ↦ le_antisymm h (hle_one _), fun h ↦ h ▸ le_rfl⟩
  have hinf_right : ∀ x y : A, x * imp x y ≤ y := fun x y ↦
    mul_comm x (imp x y) ▸ (hAdj (imp x y) x y).mpr le_rfl
  have hle_inf : ∀ z x y : A, z ≤ x → z ≤ y → z ≤ x * imp x y := fun z x y hzx hzy ↦ by
    obtain ⟨c, rfl⟩ := (hNat z x).mp hzx; exact hmono_left x ((hAdj c x y).mp (by rwa [mul_comm]))
  { toSemilatticeInf :=
      { inf x y := x * imp x y, inf_le_left x y := hmul_le_left x (imp x y)
        inf_le_right := hinf_right, le_inf := hle_inf }
    toOrderTop := { top := 1, le_top := hle_one }
    imp := imp
    imp_self x := ((hle_imp x x).mp le_rfl).symm
    mul_imp x y z := by
      have hiff : ∀ w : A, w ≤ imp (x * y) z ↔ w ≤ imp x (imp y z) := fun w ↦ by
        rw [← hAdj, ← mul_assoc, hAdj, hAdj]
      exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)
    mul_imp_comm x y := le_antisymm (hle_inf _ y x (hinf_right x y) (hmul_le_left x (imp x y)))
      (hle_inf _ x y (hinf_right y x) (hmul_le_left y (imp y x)))
    le_iff_eq_imp := hle_imp, top_eq_one := rfl, inf_eq_mul_imp _ _ := rfl }

/-- `Hoop.ofNaturallyOrdered` preserves the ambient `PartialOrder A` definitionally. -/
theorem toPartialOrder_ofNaturallyOrdered {A : Type*} [CommMonoid A] [instPO : PartialOrder A]
    (hNat : IsNaturallyOrdered A) (imp : A → A → A) (hAdj : ∀ a b c : A, a * b ≤ c ↔ a ≤ imp b c) :
    (ofNaturallyOrdered hNat imp hAdj).toPartialOrder = instPO := rfl
end Constructors

/-! ### Hájek–Bosbach Residuation, Monotonicity, and Meet-Distributivity Calculus -/

section Calculus

variable {A : Type*} [Hoop A]

@[simp] theorem le_one (x : A) : x ≤ 1 := top_eq_one (A := A) ▸ le_top

@[simp, grind =] theorem one_le_iff {x : A} : 1 ≤ x ↔ x = 1 :=
  ⟨fun h ↦ le_antisymm (le_one x) h, fun h ↦ h ▸ le_rfl⟩

@[simp, grind =] theorem imp_one (x : A) : x ⇝ 1 = 1 := ((le_iff_eq_imp x 1).mp (le_one x)).symm

@[simp, grind =] theorem one_imp (x : A) : 1 ⇝ x = x := by
  rw [← one_mul (1 ⇝ x), mul_imp_comm, imp_one, mul_one]

/-- Natural order characterization `x ≤ y ↔ x ⇝ y = 1`. -/
theorem le_iff_imp_eq_one {x y : A} : x ≤ y ↔ x ⇝ y = 1 := by rw [le_iff_eq_imp, eq_comm]

@[simp, grind =] theorem imp_eq_one_iff {x y : A} : x ⇝ y = 1 ↔ x ≤ y := le_iff_imp_eq_one.symm

/-- Multiplication in a hoop is bounded above by its left factor: `x * y ≤ x`. -/
theorem mul_le_left (x y : A) : x * y ≤ x := by
  rw [le_iff_imp_eq_one, mul_comm, mul_imp, imp_self, imp_one]

/-- Multiplication in a hoop is bounded above by its right factor: `x * y ≤ y`. -/
theorem mul_le_right (x y : A) : x * y ≤ y := mul_comm x y ▸ mul_le_left y x

/-- Multiplication in a hoop is bounded above by the infimum: `x * y ≤ x ⊓ y`. -/
theorem mul_le_inf (x y : A) : x * y ≤ x ⊓ y := le_inf (mul_le_left x y) (mul_le_right x y)

@[simp, grind =] theorem mul_eq_one_iff {x y : A} : x * y = 1 ↔ x = 1 ∧ y = 1 :=
  ⟨fun h ↦ ⟨one_le_iff.mp (h ▸ mul_le_left x y), one_le_iff.mp (h ▸ mul_le_right x y)⟩,
    fun ⟨hx, hy⟩ ↦ by rw [hx, hy, one_mul]⟩

/-- Every natural power of an element in a hoop is bounded above by `1`: `x ^ n ≤ 1`. -/
theorem pow_le_one (x : A) (n : ℕ) : x ^ n ≤ 1 := le_one (x ^ n)

/-- Natural-order divisibility characterization in a hoop: `a ≤ b ↔ ∃ c : A, b * c = a`. -/
theorem le_iff_exists_mul {a b : A} : a ≤ b ↔ ∃ c : A, b * c = a :=
  ⟨fun hab ↦ ⟨b ⇝ a, by rw [← mul_imp_comm a b, le_iff_imp_eq_one.mp hab, mul_one]⟩,
    fun ⟨c, hc⟩ ↦ hc ▸ mul_le_left b c⟩

/-- Every hoop is naturally ordered as a partially ordered commutative monoid. -/
theorem isNaturallyOrdered : IsNaturallyOrdered A := fun _ _ ↦ le_iff_exists_mul

/-- Residuation law (adjointness of multiplication and implication): `x * y ≤ z ↔ x ≤ y ⇝ z`. -/
theorem mul_le_iff_le_imp {x y z : A} : x * y ≤ z ↔ x ≤ y ⇝ z := by
  rw [le_iff_eq_imp, mul_imp, ← le_iff_eq_imp]

/-- Equivalent form of hoop residuation: `x ≤ y ⇝ z ↔ x * y ≤ z`. -/
theorem le_imp_iff {x y z : A} : x ≤ y ⇝ z ↔ x * y ≤ z := mul_le_iff_le_imp.symm

/-- Right multiplication `(· * y)` and residuation `(y ⇝ ·)` form a monotone Galois connection. -/
theorem galoisConnection_mul_imp (y : A) : GaloisConnection (· * y) (y ⇝ ·) :=
  fun _ _ ↦ mul_le_iff_le_imp

/-- Weakening inequality `y ≤ x ⇝ y` in a hoop. -/
theorem le_imp (x y : A) : y ≤ x ⇝ y := le_imp_iff.mpr (mul_le_left y x)

/-- Modus ponens / evaluation inequality `x * (x ⇝ y) ≤ y` in a hoop. -/
theorem mul_imp_le (x y : A) : x * (x ⇝ y) ≤ y := inf_eq_mul_imp x y ▸ inf_le_right

/-- Commuted evaluation inequality `(x ⇝ y) * x ≤ y` in a hoop. -/
theorem imp_mul_le (x y : A) : (x ⇝ y) * x ≤ y := mul_le_iff_le_imp.mpr le_rfl

/-- Unit inequality `y ≤ x ⇝ (x * y)` of the residuation adjunction in a hoop. -/
theorem le_imp_mul (x y : A) : y ≤ x ⇝ (x * y) := le_imp_iff.mpr (mul_comm y x).le

/-- Exchange of antecedents in nested hoop implication: `x ⇝ (y ⇝ z) = y ⇝ (x ⇝ z)`. -/
theorem imp_swap (x y z : A) : x ⇝ (y ⇝ z) = y ⇝ (x ⇝ z) := by
  rw [← mul_imp, mul_comm x y, mul_imp]

/-- Double-residuation embedding `x ≤ (x ⇝ y) ⇝ y` in a hoop. -/
theorem le_imp_imp_self (x y : A) : x ≤ (x ⇝ y) ⇝ y := le_imp_iff.mpr (mul_imp_le x y)

/-- Multiplication in a hoop is monotone in its left argument: `x ≤ y → x * z ≤ y * z`. -/
theorem mul_le_mul_right {x y : A} (h : x ≤ y) (z : A) : x * z ≤ y * z := by
  obtain ⟨c, rfl⟩ := le_iff_exists_mul.mp h; exact le_iff_exists_mul.mpr ⟨c, by ac_rfl⟩

/-- Multiplication in a hoop is monotone in its right argument: `x ≤ y → z * x ≤ z * y`. -/
theorem mul_le_mul_left {x y : A} (h : x ≤ y) (z : A) : z * x ≤ z * y := by
  rw [mul_comm z x, mul_comm z y]; exact mul_le_mul_right h z

/-- Multiplication in a hoop is monotone in both arguments: `w ≤ x → y ≤ z → w * y ≤ x * z`. -/
theorem mul_le_mul {w x y z : A} (hwx : w ≤ x) (hyz : y ≤ z) : w * y ≤ x * z :=
  le_trans (mul_le_mul_right hwx y) (mul_le_mul_left hyz x)

/-- Internal transitivity of hoop implication: `(x ⇝ y) * (y ⇝ z) ≤ x ⇝ z`. -/
theorem imp_trans_le (x y z : A) : (x ⇝ y) * (y ⇝ z) ≤ x ⇝ z := by
  rw [le_imp_iff, mul_assoc, mul_comm (y ⇝ z) x, ← mul_assoc]
  exact (mul_le_mul_right (imp_mul_le x y) (y ⇝ z)).trans (mul_imp_le y z)

/-- Hoop implication is monotone in its second argument: `x ≤ y → z ⇝ x ≤ z ⇝ y`. -/
theorem imp_le_imp_left {x y : A} (h : x ≤ y) (z : A) : z ⇝ x ≤ z ⇝ y :=
  le_imp_iff.mpr (le_trans (imp_mul_le z x) h)

/-- Hoop implication is antitone in its first argument: `x ≤ y → y ⇝ z ≤ x ⇝ z`. -/
theorem imp_le_imp_right {x y : A} (h : x ≤ y) (z : A) : y ⇝ z ≤ x ⇝ z :=
  le_imp_iff.mpr (le_trans (mul_le_mul_left h (y ⇝ z)) (imp_mul_le y z))

/-- Joint monotonicity/antitonicity of hoop implication: `w ≤ x → y ≤ z → x ⇝ y ≤ w ⇝ z`. -/
theorem imp_le_imp {w x y z : A} (hwx : w ≤ x) (hyz : y ≤ z) : x ⇝ y ≤ w ⇝ z :=
  le_trans (imp_le_imp_right hwx y) (imp_le_imp_left hyz w)

/-- When `x ≤ y`, any implication `y ⇝ z` is bounded above by `x ⇝ y` (`= 1`). -/
theorem imp_le_imp_of_le {x y : A} (h : x ≤ y) (z : A) : y ⇝ z ≤ x ⇝ y := by
  rw [le_iff_imp_eq_one.mp h]; exact le_one (y ⇝ z)

@[simp, grind =] theorem imp_imp_imp_self (x y : A) : ((x ⇝ y) ⇝ y) ⇝ y = x ⇝ y :=
  le_antisymm (imp_le_imp_right (le_imp_imp_self x y) y) (le_imp_imp_self (x ⇝ y) y)

/-- Hoop implication distributes over meets on the right: `x ⇝ (y ⊓ z) = (x ⇝ y) ⊓ (x ⇝ z)`. -/
theorem imp_inf (x y z : A) : x ⇝ (y ⊓ z) = (x ⇝ y) ⊓ (x ⇝ z) :=
  (galoisConnection_mul_imp x).u_inf

/-- Multiplication in a hoop preserves any existing binary least upper bound: if `w` is the least
upper bound of `{y, z}`, then `x * w` is the least upper bound of `{x * y, x * z}`. -/
theorem isLUB_mul {y z w : A} (x : A) (h : IsLUB {y, z} w) : IsLUB {x * y, x * z} (x * w) := by
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rintro t (rfl | rfl)
    · exact mul_le_mul_left (h.1 (Set.mem_insert y {z})) x
    · exact mul_le_mul_left (h.1 (Set.mem_insert_of_mem y rfl)) x
  · have hxy : y ≤ x ⇝ u := mul_le_iff_le_imp.mp (mul_comm x y ▸ hu (Set.mem_insert (x * y) _))
    have hxz : z ≤ x ⇝ u :=
      mul_le_iff_le_imp.mp (mul_comm x z ▸ hu (Set.mem_insert_of_mem (x * y) rfl))
    have hw : w ≤ x ⇝ u := h.2 (by rintro t (rfl | rfl); exacts [hxy, hxz])
    exact mul_comm w x ▸ mul_le_iff_le_imp.mpr hw

/-- Equational binary join preservation under multiplication: if `w` is the least upper bound of
`{y, z}` and `u` is the least upper bound of `{x * y, x * z}`, then `x * w = u`. -/
theorem mul_sup_of_isLUB {x y z w u : A} (hw : IsLUB {y, z} w) (hu : IsLUB {x * y, x * z} u) :
    x * w = u :=
  (isLUB_mul x hw).unique hu

/-- Hoop implication turns any existing binary least upper bound in its first argument into an
infimum: if `w` is the least upper bound of `{x, y}`, then `w ⇝ z = (x ⇝ z) ⊓ (y ⇝ z)`. -/
theorem imp_of_isLUB {x y w : A} (z : A) (h : IsLUB {x, y} w) : w ⇝ z = (x ⇝ z) ⊓ (y ⇝ z) := by
  refine le_antisymm (le_inf (imp_le_imp_right (h.1 (Set.mem_insert x {y})) z)
    (imp_le_imp_right (h.1 (Set.mem_insert_of_mem x rfl)) z)) ?_
  set u := (x ⇝ z) ⊓ (y ⇝ z)
  have hwu : w ≤ u ⇝ z := h.2 (by
    rintro t (rfl | rfl)
    · rw [le_imp_iff, mul_comm, mul_le_iff_le_imp]; exact inf_le_left
    · rw [le_imp_iff, mul_comm, mul_le_iff_le_imp]; exact inf_le_right)
  rw [le_imp_iff, mul_comm]; exact mul_le_iff_le_imp.mpr hwu

/-- Multiplication distributes over meets on the left: `x * (y ⊓ z) = (x * y) ⊓ (x * z)`. -/
theorem mul_inf (x y z : A) : x * (y ⊓ z) = (x * y) ⊓ (x * z) := by
  refine le_antisymm (le_inf (mul_le_mul_left inf_le_left x) (mul_le_mul_left inf_le_right x)) ?_
  calc
    (x * y) ⊓ (x * z) = x * (y * (y ⇝ (x ⇝ (x * z)))) := by
      rw [inf_eq_mul_imp, mul_assoc x y _, mul_comm x y, mul_imp y x (x * z)]
    _ = x * (x ⇝ (x * z)) * ((x ⇝ (x * z)) ⇝ y) := by
      rw [mul_imp_comm y (x ⇝ (x * z)), mul_assoc]
    _ ≤ x * z * (z ⇝ y) := mul_le_mul (mul_imp_le x (x * z)) (imp_le_imp_right (le_imp_mul x z) y)
    _ = x * (y ⊓ z) := by rw [mul_assoc, ← inf_eq_mul_imp z y, inf_comm]

/-- Multiplication distributes over meets on the right: `(x ⊓ y) * z = (x * z) ⊓ (y * z)`. -/
theorem inf_mul (x y z : A) : (x ⊓ y) * z = (x * z) ⊓ (y * z) := by
  rw [mul_comm (x ⊓ y) z, mul_inf, mul_comm z x, mul_comm z y]

/-- Meet in a hoop distributes over any existing binary least upper bound: if `w` is the least
upper bound of `{y, z}`, then `x ⊓ w` is the least upper bound of `{x ⊓ y, x ⊓ z}`. -/
theorem isLUB_inf {y z w : A} (x : A) (h : IsLUB {y, z} w) : IsLUB {x ⊓ y, x ⊓ z} (x ⊓ w) := by
  have hy : y ≤ w := h.1 (by simp)
  have hz : z ≤ w := h.1 (by simp)
  refine ⟨?_, fun u hu ↦ ?_⟩
  · rintro t (rfl | rfl); exacts [inf_le_inf_left x hy, inf_le_inf_left x hz]
  · set t := x ⊓ w
    have htw : w * (w ⇝ t) = t := by rw [← inf_eq_mul_imp]; exact inf_eq_right.mpr inf_le_right
    have hlub := isLUB_mul (w ⇝ t) h; rw [mul_comm (w ⇝ t) w, htw] at hlub
    have hstep : ∀ {v : A}, v ≤ w → x ⊓ v ≤ u → (w ⇝ t) * v ≤ u := fun {v} hvw hvu ↦ by
      calc
        (w ⇝ t) * v ≤ v * (v ⇝ t) := mul_comm (w ⇝ t) v ▸ mul_le_mul_left (imp_le_imp_right hvw t) v
        _ = v ⊓ t := (inf_eq_mul_imp v t).symm
        _ ≤ x ⊓ v := le_inf (inf_le_right.trans inf_le_left) inf_le_left
        _ ≤ u := hvu
    exact hlub.2 (by
      rintro s (rfl | rfl); exacts [hstep hy (hu (by simp)), hstep hz (hu (by simp))])

/-- Equational Galatos–Tsinakis law: `IsLUB {y, z} w → IsLUB {x ⊓ y, x ⊓ z} u → x ⊓ w = u`. -/
theorem inf_sup_left_of_isLUB {x y z w u : A} (hw : IsLUB {y, z} w) (hu : IsLUB {x ⊓ y, x ⊓ z} u) :
    x ⊓ w = u := (isLUB_inf x hw).unique hu

/-! ### Principal Downsets and Idempotents -/

/-- The principal downset `(x] = {a : A | a ≤ x}` generated by `x` in a hoop `A`. -/
@[expose] def principalDownset (x : A) : Set A := Set.Iic x

/-- Definitional expansion of `Hoop.principalDownset` as `Set.Iic x`. -/
theorem principalDownset_def (x : A) : principalDownset x = Set.Iic x := rfl

@[simp, grind =] theorem mem_principalDownset_iff {x a : A} : a ∈ principalDownset x ↔ a ≤ x :=
  Iff.rfl

/-- Every element belongs to its own principal downset `(x]`. -/
theorem self_mem_principalDownset (x : A) : x ∈ principalDownset x := le_rfl

/-- Principal downsets in a hoop are closed under all existing binary joins. -/
theorem isLUB_mem_principalDownset {x a b w : A} (hw : IsLUB {a, b} w)
    (ha : a ∈ principalDownset x) (hb : b ∈ principalDownset x) : w ∈ principalDownset x :=
  hw.2 (by rintro t (rfl | rfl); exacts [ha, hb])

/-- The principal order ideal `(x]` generated by `x : A`. -/
@[expose] def principalDownsetIdeal (x : A) : Order.Ideal A := Order.Ideal.principal x

/-- Definitional expansion of `Hoop.principalDownsetIdeal` as `Order.Ideal.principal x`. -/
theorem principalDownsetIdeal_def (x : A) :
    principalDownsetIdeal x = Order.Ideal.principal x := rfl

@[simp, grind =] theorem coe_principalDownsetIdeal (x : A) :
    (principalDownsetIdeal x : Set A) = principalDownset x := rfl

@[simp, grind =] theorem mem_principalDownsetIdeal_iff {x a : A} :
    a ∈ principalDownsetIdeal x ↔ a ≤ x := Iff.rfl

/-- An element `x` of a hoop `A` is *idempotent* if `x * x = x`. -/
@[expose] def IsIdempotent (x : A) : Prop := x * x = x

/-- Definitional expansion of `Hoop.IsIdempotent`. -/
theorem isIdempotent_def (x : A) : IsIdempotent x = (x * x = x) := rfl

@[simp, grind =] theorem isIdempotent_iff {x : A} : IsIdempotent x ↔ x * x = x := Iff.rfl

variable (A) in
/-- The set `Id(A) = {x : A | x * x = x}` of idempotent elements of a hoop `A`. -/
@[expose] def idempotents : Set A := {x : A | x * x = x}

variable (A) in
/-- Definitional expansion of `Hoop.idempotents`. -/
theorem idempotents_def : idempotents A = {x : A | x * x = x} := rfl

@[simp, grind =] theorem mem_idempotents_iff {x : A} : x ∈ idempotents A ↔ x * x = x := Iff.rfl

/-- The multiplicative identity `1` is idempotent: `1 ∈ Id(A)`. -/
theorem one_mem_idempotents : (1 : A) ∈ idempotents A := mul_one 1

/-- The idempotent set `Id(A)` of a hoop is closed under multiplication. -/
theorem mul_mem_idempotents {x y : A} (hx : x ∈ idempotents A) (hy : y ∈ idempotents A) :
    x * y ∈ idempotents A := by
  rw [mem_idempotents_iff] at hx hy ⊢
  exact (by ac_rfl : x * y * (x * y) = x * x * (y * y)).trans (by rw [hx, hy])

/-- Multiplication by an idempotent element `x ∈ Id(A)` coincides with meet: `x * y = x ⊓ y`. -/
theorem mul_eq_inf_of_mem_idempotents {x : A} (hx : x ∈ idempotents A) (y : A) :
    x * y = x ⊓ y := by
  rw [mem_idempotents_iff] at hx
  calc
    x * y = (x * x) ⊓ (x * y) := by rw [hx, inf_eq_right.mpr (mul_le_left x y)]
    _ = x * x * (x ⇝ y) := by rw [← mul_inf x x y, inf_eq_mul_imp, mul_assoc]
    _ = x ⊓ y := by rw [hx, ← inf_eq_mul_imp x y]

/-- The idempotent set `Id(A)` of a hoop is closed under infimum `⊓`. -/
theorem inf_mem_idempotents {x y : A} (hx : x ∈ idempotents A) (hy : y ∈ idempotents A) :
    x ⊓ y ∈ idempotents A := mul_eq_inf_of_mem_idempotents hx y ▸ mul_mem_idempotents hx hy
end Calculus

/-! ### Galatos–Tsinakis Distributivity and Finite Hoops -/

section GalatosTsinakis
/-- Galatos–Tsinakis theorem: any hoop equipped with a binary least-upper-bound operation `sup`
forms a `DistribLattice` sharing `SemilatticeInf A` definitionally. -/
@[expose, instance_reducible]
def toDistribLatticeOfSup {A : Type*} [Hoop A] (sup : A → A → A)
    (hLUB : ∀ x y : A, IsLUB {x, y} (sup x y)) : DistribLattice A :=
  let instLat : Lattice A :=
    { sup := sup, le_sup_left := fun x y ↦ (hLUB x y).1 (by simp)
      le_sup_right := fun x y ↦ (hLUB x y).1 (by simp)
      sup_le := fun x y z hxz hyz ↦ (hLUB x y).2 (by rintro t (rfl | rfl); exacts [hxz, hyz]) }
  @DistribLattice.ofInfSupLe A instLat fun a b c ↦
    (inf_sup_left_of_isLUB (hLUB b c) (hLUB (a ⊓ b) (a ⊓ c))).le

/-- `Hoop.toDistribLatticeOfSup` preserves `SemilatticeInf A` definitionally. -/
theorem toSemilatticeInf_toDistribLatticeOfSup {A : Type*} [Hoop A] (sup : A → A → A)
    (hLUB : ∀ x y : A, IsLUB {x, y} (sup x y)) :
    (toDistribLatticeOfSup sup hLUB).toSemilatticeInf = (inferInstance : SemilatticeInf A) := rfl

/-- Galatos–Tsinakis theorem for an existing `Lattice A` sharing `Hoop.toSemilatticeInf`. -/
@[expose, instance_reducible]
def toDistribLattice {A : Type*} [Hoop A] (L : Lattice A)
    (hL : L.toSemilatticeInf = Hoop.toSemilatticeInf) : DistribLattice A :=
  @DistribLattice.ofInfSupLe A L fun a b c ↦ by
    have hle : ∀ u v : A, @LE.le A L.toPartialOrder.toLE u v ↔
        @LE.le A Hoop.toSemilatticeInf.toPartialOrder.toLE u v := fun u v ↦
      of_eq (congrArg (fun S : SemilatticeInf A ↦ @LE.le A S.toPartialOrder.toLE u v) hL)
    have hinf : ∀ u v : A, @Min.min A L.toSemilatticeInf.toMin u v =
        @Min.min A Hoop.toSemilatticeInf.toMin u v := fun u v ↦
      congrArg (fun S : SemilatticeInf A ↦ @Min.min A S.toMin u v) hL
    have hlub : ∀ u v : A, @IsLUB A Hoop.toSemilatticeInf.toPartialOrder.toLE {u, v} (L.sup u v) :=
      fun u v ↦
        ⟨by rintro t (rfl | rfl); exacts [(hle _ _).mp (L.le_sup_left t v),
            (hle _ _).mp (L.le_sup_right u t)],
        fun z hz ↦ (hle _ _).mp (L.sup_le _ _ _ ((hle _ _).mpr (hz (Set.mem_insert u {v})))
          ((hle _ _).mpr (hz (Set.mem_insert_of_mem u rfl))))⟩
    change @LE.le A L.toPartialOrder.toLE (@Min.min A L.toSemilatticeInf.toMin a (L.sup b c))
      (L.sup (@Min.min A L.toSemilatticeInf.toMin a b) (@Min.min A L.toSemilatticeInf.toMin a c))
    rw [hle, hinf, hinf, hinf]
    exact (hle _ _).mp (inf_sup_left_of_isLUB (hlub b c)
      (hlub (@Min.min A Hoop.toSemilatticeInf.toMin a b)
        (@Min.min A Hoop.toSemilatticeInf.toMin a c))).le

/-- Every finite hoop possesses a least element `⊥` given by the infimum of all its elements. -/
@[expose, instance_reducible]
noncomputable def finiteOrderBot (A : Type*) [Hoop A] [Finite A] : OrderBot A where
  bot := let _ := Fintype.ofFinite A; Finset.univ.inf' ⟨(1 : A), Finset.mem_univ 1⟩ id
  bot_le x := by let _ := Fintype.ofFinite A; exact Finset.inf'_le id (Finset.mem_univ x)

/-- Every finite hoop carries a canonical `DistribLattice` structure sharing `SemilatticeInf A`
definitionally. -/
@[expose, instance_reducible]
noncomputable def finiteDistribLattice (A : Type*) [Hoop A] [Finite A] : DistribLattice A :=
  toDistribLatticeOfSup
    (fun x y ↦
      let _ := Fintype.ofFinite A
      (@Finset.filter A (fun u ↦ x ≤ u ∧ y ≤ u) (Classical.decPred _) Finset.univ).inf'
        ⟨1, @Finset.mem_filter A _ (Classical.decPred _) _ _ |>.mpr
          ⟨Finset.mem_univ 1, le_one x, le_one y⟩⟩ id)
    (fun x y ↦ by
      let _ := Fintype.ofFinite A; let dp := Classical.decPred (fun u : A ↦ x ≤ u ∧ y ≤ u)
      refine ⟨?_, fun z hz ↦ Finset.inf'_le id ((@Finset.mem_filter A _ dp _ _).mpr
        ⟨Finset.mem_univ z, hz (by simp), hz (by simp)⟩)⟩
      rintro t (rfl | rfl)
      · exact Finset.le_inf' _ _ fun u hu ↦ ((@Finset.mem_filter A _ dp _ _).mp hu).2.1
      · exact Finset.le_inf' _ _ fun u hu ↦ ((@Finset.mem_filter A _ dp _ _).mp hu).2.2)

/-- `Hoop.finiteDistribLattice A` preserves `SemilatticeInf A` definitionally. -/
theorem toSemilatticeInf_finiteDistribLattice (A : Type*) [Hoop A] [Finite A] :
    (finiteDistribLattice A).toSemilatticeInf = (inferInstance : SemilatticeInf A) := rfl
end GalatosTsinakis
end Hoop

/-! ### Canonical Hoop Instances and Bridges -/

section CanonicalInstances
open scoped Hoop

namespace PUnit
/-- Trivial one-element hoop structure on `PUnit`. -/
instance instHoop : Hoop PUnit where
  imp _ _ := PUnit.unit; imp_self _ := rfl; mul_imp _ _ _ := rfl; mul_imp_comm _ _ := rfl
  le_iff_eq_imp _ _ := by simp
  top_eq_one := rfl; inf_eq_mul_imp _ _ := rfl
end PUnit

namespace Bool
/-- Canonical two-element Boolean hoop structure on `Bool` (`* = &&`, `1 = true`, `⇝ = !· || ·`). -/
instance instHoop : Hoop Bool where
  imp x y := !x || y
  imp_self x := by cases x <;> rfl
  mul_imp x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_imp_comm x y := by cases x <;> cases y <;> rfl
  le_iff_eq_imp x y := by cases x <;> cases y <;> decide
  top_eq_one := rfl; inf_eq_mul_imp x y := by cases x <;> cases y <;> rfl
end Bool

namespace Hoop
/-- Evaluation of hoop implication `x ⇝ y` on `Bool`. -/
@[simp, grind =] theorem bool_imp_eq (x y : Bool) : (x ⇝ y) = (!x || y) := rfl
end Hoop

namespace Prod
/-- Componentwise hoop structure on binary Cartesian products `A × B`. -/
instance instHoop {A B : Type*} [Hoop A] [Hoop B] : Hoop (A × B) where
  imp x y := (x.1 ⇝ y.1, x.2 ⇝ y.2); imp_self x := Prod.ext (Hoop.imp_self x.1) (Hoop.imp_self x.2)
  mul_imp x y z := Prod.ext (Hoop.mul_imp x.1 y.1 z.1) (Hoop.mul_imp x.2 y.2 z.2)
  mul_imp_comm x y := Prod.ext (Hoop.mul_imp_comm x.1 y.1) (Hoop.mul_imp_comm x.2 y.2)
  le_iff_eq_imp x y := by
    change x.1 ≤ y.1 ∧ x.2 ≤ y.2 ↔ (1, 1) = (x.1 ⇝ y.1, x.2 ⇝ y.2)
    rw [Prod.ext_iff, Hoop.le_iff_eq_imp, Hoop.le_iff_eq_imp]
  top_eq_one := Prod.ext Hoop.top_eq_one Hoop.top_eq_one
  inf_eq_mul_imp x y := Prod.ext (Hoop.inf_eq_mul_imp x.1 y.1) (Hoop.inf_eq_mul_imp x.2 y.2)

@[simp, grind =] theorem fst_imp {A B : Type*} [Hoop A] [Hoop B] (x y : A × B) :
    (x ⇝ y).1 = (x.1 ⇝ y.1) := rfl

@[simp, grind =] theorem snd_imp {A B : Type*} [Hoop A] [Hoop B] (x y : A × B) :
    (x ⇝ y).2 = (x.2 ⇝ y.2) := rfl

@[simp, grind =] theorem mk_imp_mk {A B : Type*} [Hoop A] [Hoop B] (a₁ a₂ : A) (b₁ b₂ : B) :
    ((a₁, b₁) ⇝ (a₂, b₂)) = (a₁ ⇝ a₂, b₁ ⇝ b₂) := rfl
end Prod

namespace Pi
/-- Pointwise hoop structure on indexed direct products `∀ i, A i`. -/
instance instHoop {ι : Type*} {A : ι → Type*} [∀ i, Hoop (A i)] : Hoop (∀ i, A i) where
  imp f g i := f i ⇝ g i; imp_self f := funext fun i ↦ Hoop.imp_self (f i)
  mul_imp f g h := funext fun i ↦ Hoop.mul_imp (f i) (g i) (h i)
  mul_imp_comm f g := funext fun i ↦ Hoop.mul_imp_comm (f i) (g i)
  le_iff_eq_imp f g := by
    change (∀ i, f i ≤ g i) ↔ (fun _ ↦ 1) = fun i ↦ (f i ⇝ g i)
    rw [funext_iff]; exact forall_congr' fun i ↦ Hoop.le_iff_eq_imp (f i) (g i)
  top_eq_one := funext fun _ ↦ Hoop.top_eq_one
  inf_eq_mul_imp f g := funext fun i ↦ Hoop.inf_eq_mul_imp (f i) (g i)

@[simp, grind =] theorem imp_apply {ι : Type*} {A : ι → Type*} [∀ i, Hoop (A i)]
    (f g : ∀ i, A i) (i : ι) : (f ⇝ g) i = (f i ⇝ g i) := rfl
end Pi

namespace ULift
/-- Canonical hoop structure on the universe lift `ULift A` of any hoop `A`. -/
instance instHoop.{w, u} {A : Type u} [Hoop A] : Hoop (ULift.{w, u} A) where
  imp a b := ULift.up (a.down ⇝ b.down); imp_self a := ULift.ext (Hoop.imp_self a.down)
  mul_imp a b c := ULift.ext (Hoop.mul_imp a.down b.down c.down)
  mul_imp_comm a b := ULift.ext (Hoop.mul_imp_comm a.down b.down)
  le_iff_eq_imp a b := (Hoop.le_iff_eq_imp a.down b.down).trans
    ⟨fun h ↦ ULift.ext h, fun h ↦ congrArg ULift.down h⟩
  top_eq_one := ULift.ext Hoop.top_eq_one
  inf_eq_mul_imp a b := ULift.ext (Hoop.inf_eq_mul_imp a.down b.down)

@[simp, grind =] theorem down_imp.{w, u} {A : Type u} [Hoop A] (a b : ULift.{w, u} A) :
    (a ⇝ b).down = (a.down ⇝ b.down) := rfl

@[simp, grind =] theorem up_imp.{w, u} {A : Type u} [Hoop A] (a b : A) :
    ULift.up.{w} (a ⇝ b) = (ULift.up.{w} a ⇝ ULift.up.{w} b) := rfl
end ULift

/-- Every Heyting algebra `(H, ⊓, ⊔, ⇨, ⊥, ⊤)` carries a canonical idempotent hoop structure with
`x * y = x ⊓ y`, `1 = ⊤`, and `x ⇝ y = x ⇨ y`, sharing `SemilatticeInf H` and `OrderTop H`
definitionally. -/
@[expose, instance_reducible]
def HeytingAlgebra.toHoop (H : Type*) [HeytingAlgebra H] : Hoop H where
  toCommMonoid :=
    { one := ⊤, mul := (· ⊓ ·), mul_assoc := inf_assoc, one_mul := top_inf_eq, mul_one := inf_top_eq
      mul_comm := inf_comm }
  imp := (· ⇨ ·); imp_self _ := himp_self
  mul_imp x y z := (himp_himp x y z).symm
  mul_imp_comm x y := by
    change x ⊓ (x ⇨ y) = y ⊓ (y ⇨ x); rw [inf_himp_self, inf_himp_self, inf_comm]
  le_iff_eq_imp x y := by change x ≤ y ↔ (⊤ : H) = (x ⇨ y); rw [eq_comm, himp_eq_top_iff]
  top_eq_one := rfl; inf_eq_mul_imp x y := (inf_himp_self x y).symm

@[simp, grind =] theorem HeytingAlgebra.imp_toHoop {H : Type*} [HeytingAlgebra H] (x y : H) :
    (HeytingAlgebra.toHoop H).imp x y = (x ⇨ y) := rfl

/-- Every `BLAlgebra` carries a canonical hoop structure with `x ⇝ y = BLAlgebra.resid x y`,
sharing its `CommMonoid`, `SemilatticeInf`, and `OrderTop` structures definitionally. -/
@[expose, instance_reducible]
def BLAlgebra.toHoop (L : Type*) [BLAlgebra L] : Hoop L where
  imp := BLAlgebra.resid; imp_self := BLAlgebra.resid_self
  mul_imp x y z := (BLAlgebra.resid_resid_eq_mul_resid x y z).symm
  mul_imp_comm x y := by rw [← BLAlgebra.inf_eq_mul_resid, ← BLAlgebra.inf_eq_mul_resid, inf_comm]
  le_iff_eq_imp x y := by rw [BLAlgebra.le_iff_resid_eq_one, eq_comm]
  top_eq_one := BLAlgebra.one_eq_top.symm; inf_eq_mul_imp := BLAlgebra.inf_eq_mul_resid

@[simp, grind =] theorem BLAlgebra.imp_toHoop {L : Type*} [BLAlgebra L] (x y : L) :
    (BLAlgebra.toHoop L).imp x y = BLAlgebra.resid x y := rfl

namespace MVAlgebra

/-- Type synonym equipping a Chang `MVAlgebra M` with its canonical hoop, `OrderBot`, and
`DistribLattice` structures. -/
@[expose] def AsHoop (M : Type*) : Type _ := M

namespace AsHoop

/-- Canonical wrapper from `M` into `MVAlgebra.AsHoop M`. -/
@[expose] def toHoop {M : Type*} (x : M) : AsHoop M := x

/-- Canonical unwrapper from `MVAlgebra.AsHoop M` back to `M`. -/
@[expose] def ofHoop {M : Type*} (x : AsHoop M) : M := x

/-- Bundled equivalence `M ≃ MVAlgebra.AsHoop M` given by `toHoop` and `ofHoop`. -/
@[expose] def equiv (M : Type*) : M ≃ AsHoop M := ⟨toHoop, ofHoop, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional expansion of `MVAlgebra.AsHoop.equiv`. -/
theorem equiv_def (M : Type*) : equiv M = ⟨toHoop, ofHoop, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply {M : Type*} (x : M) : equiv M x = toHoop x := rfl

@[simp, grind =] theorem equiv_symm_apply {M : Type*} (x : AsHoop M) :
    (equiv M).symm x = ofHoop x := rfl

@[simp, grind =] theorem toHoop_ofHoop {M : Type*} (x : AsHoop M) : toHoop (ofHoop x) = x := rfl

@[simp, grind =] theorem ofHoop_toHoop {M : Type*} (x : M) : ofHoop (toHoop x) = x := rfl

/-- `MVAlgebra.AsHoop.toHoop` is injective. -/
theorem toHoop_injective {M : Type*} : Function.Injective (toHoop (M := M)) := (equiv M).injective

/-- `MVAlgebra.AsHoop.ofHoop` is injective. -/
theorem ofHoop_injective {M : Type*} : Function.Injective (ofHoop (M := M)) :=
  (equiv M).symm.injective

@[simp, grind =] theorem toHoop_inj {M : Type*} {x y : M} : toHoop x = toHoop y ↔ x = y :=
  toHoop_injective.eq_iff

@[simp, grind =] theorem ofHoop_inj {M : Type*} {x y : AsHoop M} : ofHoop x = ofHoop y ↔ x = y :=
  ofHoop_injective.eq_iff

/-- `MVAlgebra.AsHoop M` inherits finiteness from `M`. -/
instance instFinite {M : Type*} [Finite M] : Finite (AsHoop M) := Finite.of_equiv M (equiv M)

/-- `MVAlgebra.AsHoop M` inherits nontriviality from `M`. -/
instance instNontrivial {M : Type*} [Nontrivial M] : Nontrivial (AsHoop M) :=
  (equiv M).symm.nontrivial

/-- `MVAlgebra.AsHoop M` inherits subsingletonity from `M`. -/
instance instSubsingleton {M : Type*} [Subsingleton M] : Subsingleton (AsHoop M) :=
  (equiv M).symm.injective.subsingleton

/-- `MVAlgebra.AsHoop M` inherits decidable equality from `M`. -/
instance instDecidableEq {M : Type*} [DecidableEq M] : DecidableEq (AsHoop M) :=
  fun x y ↦ decidable_of_iff (ofHoop x = ofHoop y) ofHoop_inj

section MVInstances
open _root_.MVAlgebra
variable {M : Type*} [MVAlgebra M]
/-- `MVAlgebra.AsHoop M` is inhabited by `toHoop mvOne`. -/
instance instInhabited : Inhabited (AsHoop M) := ⟨toHoop mvOne⟩

/-- Canonical `DistribLattice` structure on `MVAlgebra.AsHoop M` (`≤ = mvLe`, `⊔ = mvSup`,
`⊓ = mvInf`). -/
instance instDistribLattice : DistribLattice (AsHoop M) where
  le x y := mvLe (ofHoop x) (ofHoop y); sup x y := toHoop (mvSup (ofHoop x) (ofHoop y))
  inf x y := toHoop (mvInf (ofHoop x) (ofHoop y)); le_refl x := mvLe_refl (ofHoop x)
  le_trans _ _ _ := mvLe_trans; le_antisymm _ _ hxy hyx := ofHoop_injective (mvLe_antisymm hxy hyx)
  le_sup_left x y := mvLe_mvSup_left (ofHoop x) (ofHoop y)
  le_sup_right x y := mvLe_mvSup_right (ofHoop x) (ofHoop y); sup_le _ _ _ := mvSup_le
  inf_le_left x y := mvInf_le_left (ofHoop x) (ofHoop y)
  inf_le_right x y := mvInf_le_right (ofHoop x) (ofHoop y); le_inf _ _ _ := le_mvInf
  le_sup_inf x y z := by
    change mvLe (mvInf (mvSup (ofHoop x) (ofHoop y)) (mvSup (ofHoop x) (ofHoop z)))
      (mvSup (ofHoop x) (mvInf (ofHoop y) (ofHoop z)))
    rw [← mvSup_mvInf_left]; exact mvLe_refl _

/-- Canonical `OrderBot` structure on `MVAlgebra.AsHoop M` with `⊥ = toHoop mvZero`. -/
instance instOrderBot : OrderBot (AsHoop M) where
  bot := toHoop mvZero; bot_le x := zero_mvLe (ofHoop x)

/-- Canonical `Hoop` structure on `MVAlgebra.AsHoop M` (`1 = mvOne`, `* = mvMul`, `⇝ = mvImp`),
sharing `SemilatticeInf` definitionally with `DistribLattice`. -/
instance instHoop : Hoop (AsHoop M) where
  toCommMonoid :=
    { one := toHoop mvOne, mul x y := toHoop (mvMul (ofHoop x) (ofHoop y))
      mul_assoc x y z := congrArg toHoop (mvMul_assoc (ofHoop x) (ofHoop y) (ofHoop z))
      one_mul x := congrArg toHoop (one_mvMul (ofHoop x))
      mul_one x := congrArg toHoop (mvMul_one (ofHoop x))
      mul_comm x y := congrArg toHoop (mvMul_comm (ofHoop x) (ofHoop y)) }
  toOrderTop := { top := toHoop mvOne, le_top x := mvLe_one (ofHoop x) }
  imp x y := toHoop (mvImp (ofHoop x) (ofHoop y))
  imp_self x := congrArg toHoop (mvImp_self (ofHoop x))
  mul_imp x y z := by
    change toHoop (mvImp (mvMul (ofHoop x) (ofHoop y)) (ofHoop z)) =
      toHoop (mvImp (ofHoop x) (mvImp (ofHoop y) (ofHoop z)))
    apply congrArg toHoop
    have hiff : ∀ w : M, mvLe w (mvImp (mvMul (ofHoop x) (ofHoop y)) (ofHoop z)) ↔
        mvLe w (mvImp (ofHoop x) (mvImp (ofHoop y) (ofHoop z))) := fun w ↦ by
      rw [← mvLe_mvMul_iff_mvLe_mvImp, mvMul_comm (ofHoop x) (ofHoop y), mvMul_assoc,
        mvLe_mvMul_iff_mvLe_mvImp, mvLe_mvMul_iff_mvLe_mvImp]
    exact mvLe_antisymm ((hiff _).mp (mvLe_refl _)) ((hiff _).mpr (mvLe_refl _))
  mul_imp_comm x y := by
    change toHoop (mvMul (ofHoop x) (mvImp (ofHoop x) (ofHoop y))) =
      toHoop (mvMul (ofHoop y) (mvImp (ofHoop y) (ofHoop x)))
    rw [← mvInf_eq_mvMul_mvImp, ← mvInf_eq_mvMul_mvImp, mvInf_comm]
  le_iff_eq_imp x y := by
    change mvLe (ofHoop x) (ofHoop y) ↔ toHoop mvOne = toHoop (mvImp (ofHoop x) (ofHoop y))
    rw [toHoop_inj, mvLe_iff_mvImp_eq_one, eq_comm]
  top_eq_one := rfl
  inf_eq_mul_imp x y := congrArg toHoop (mvInf_eq_mvMul_mvImp (ofHoop x) (ofHoop y))

/-- `DistribLattice` and `Hoop` on `MVAlgebra.AsHoop M` share the exact same `SemilatticeInf`. -/
theorem toSemilatticeInf_eq :
    (instDistribLattice (M := M)).toSemilatticeInf = (instHoop (M := M)).toSemilatticeInf := rfl

@[simp, grind =] theorem toHoop_le_toHoop_iff {x y : M} : toHoop x ≤ toHoop y ↔ mvLe x y := Iff.rfl

@[simp, grind =] theorem ofHoop_le_ofHoop_iff {x y : AsHoop M} :
    mvLe (ofHoop x) (ofHoop y) ↔ x ≤ y := Iff.rfl

@[simp, grind =] theorem ofHoop_one : ofHoop (1 : AsHoop M) = mvOne := rfl

@[simp, grind =] theorem ofHoop_top : ofHoop (⊤ : AsHoop M) = mvOne := rfl

@[simp, grind =] theorem ofHoop_bot : ofHoop (⊥ : AsHoop M) = mvZero := rfl

@[simp, grind =] theorem ofHoop_mul (x y : AsHoop M) :
    ofHoop (x * y) = mvMul (ofHoop x) (ofHoop y) := rfl

@[simp, grind =] theorem ofHoop_imp (x y : AsHoop M) :
    ofHoop (x ⇝ y) = mvImp (ofHoop x) (ofHoop y) := rfl

@[simp, grind =] theorem ofHoop_inf (x y : AsHoop M) :
    ofHoop (x ⊓ y) = mvInf (ofHoop x) (ofHoop y) := rfl

@[simp, grind =] theorem ofHoop_sup (x y : AsHoop M) :
    ofHoop (x ⊔ y) = mvSup (ofHoop x) (ofHoop y) := rfl

@[simp, grind =] theorem toHoop_mvOne : toHoop (mvOne : M) = 1 := rfl

@[simp, grind =] theorem toHoop_mvZero : toHoop (mvZero : M) = ⊥ := rfl

@[simp, grind =] theorem toHoop_mvMul (x y : M) : toHoop (mvMul x y) = toHoop x * toHoop y := rfl

@[simp, grind =] theorem toHoop_mvImp (x y : M) : toHoop (mvImp x y) = (toHoop x ⇝ toHoop y) := rfl

@[simp, grind =] theorem toHoop_mvInf (x y : M) : toHoop (mvInf x y) = toHoop x ⊓ toHoop y := rfl

@[simp, grind =] theorem toHoop_mvSup (x y : M) : toHoop (mvSup x y) = toHoop x ⊔ toHoop y := rfl
end MVInstances
end AsHoop
end MVAlgebra

/-! ### The Unbounded Cancellative Hoop `NonposIntHoop` on `ℤ≤0` -/

/-- Carrier of the unbounded cancellative hoop of non-positive integers `{n : ℤ // n ≤ 0}`. -/
@[expose] def NonposIntHoop : Type := {n : ℤ // n ≤ 0}

namespace NonposIntHoop
/-- Construct an element of `NonposIntHoop` from an integer `n ≤ 0`. -/
@[expose] def mk (n : ℤ) (hn : n ≤ 0) : NonposIntHoop := ⟨n, hn⟩

/-- Underlying integer value of an element of `NonposIntHoop`. -/
@[expose] def val (a : NonposIntHoop) : ℤ := a.1

/-- Every element of `NonposIntHoop` has non-positive underlying integer value. -/
theorem val_nonpos (a : NonposIntHoop) : a.val ≤ 0 := a.2

/-- Extensionality for `NonposIntHoop`: elements with equal integer values are equal. -/
@[ext] theorem ext {a b : NonposIntHoop} (h : a.val = b.val) : a = b := Subtype.ext h

@[simp, grind =] theorem val_mk (n : ℤ) (hn : n ≤ 0) : (mk n hn).val = n := rfl

@[simp, grind =] theorem mk_val (a : NonposIntHoop) : mk a.val a.val_nonpos = a := rfl

/-- Decidable equality on `NonposIntHoop`. -/
instance instDecidableEq : DecidableEq NonposIntHoop :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ⟨ext, congrArg val⟩

/-- Canonical hoop structure on `NonposIntHoop` (`* = +`, `1 = 0`, `a ⇝ b = min 0 (b - a)`). -/
instance instHoop : Hoop NonposIntHoop :=
  let semi : SemilatticeInf NonposIntHoop :=
    { le a b := a.1 ≤ b.1, le_refl a := le_refl a.1, le_trans _ _ _ := le_trans
      le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
      inf a b := ⟨min a.1 b.1, le_trans (min_le_left a.1 b.1) a.2⟩
      inf_le_left a b := min_le_left a.1 b.1, inf_le_right a b := min_le_right a.1 b.1
      le_inf _ _ _ := le_min }
  { toCommMonoid :=
      { one := ⟨0, le_rfl⟩, mul a b := ⟨a.1 + b.1, add_nonpos a.2 b.2⟩
        mul_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
        one_mul a := Subtype.ext (zero_add a.1)
        mul_one a := Subtype.ext (add_zero a.1), mul_comm a b := Subtype.ext (add_comm a.1 b.1) }
    toSemilatticeInf := semi
    toOrderTop := { top := ⟨0, le_rfl⟩, le_top a := a.2 }
    imp a b := ⟨min 0 (b.1 - a.1), min_le_left 0 (b.1 - a.1)⟩
    imp_self a := Subtype.ext (by change min 0 (a.1 - a.1) = 0; omega)
    mul_imp a b c := Subtype.ext (by
      have ha := a.2
      change min 0 (c.1 - (a.1 + b.1)) = min 0 (min 0 (c.1 - b.1) - a.1); omega)
    mul_imp_comm a b := Subtype.ext (by
      change a.1 + min 0 (b.1 - a.1) = b.1 + min 0 (a.1 - b.1); omega)
    le_iff_eq_imp a b := by
      change a.1 ≤ b.1 ↔ (⟨0, le_rfl⟩ : NonposIntHoop) = ⟨min 0 (b.1 - a.1), _⟩
      rw [Subtype.ext_iff]; change a.1 ≤ b.1 ↔ 0 = min 0 (b.1 - a.1); omega
    top_eq_one := rfl
    inf_eq_mul_imp a b := Subtype.ext (by change min a.1 b.1 = a.1 + min 0 (b.1 - a.1); omega) }

@[simp, grind =] theorem val_one : (1 : NonposIntHoop).val = 0 := rfl

@[simp, grind =] theorem val_top : (⊤ : NonposIntHoop).val = 0 := rfl

@[simp, grind =] theorem val_mul (a b : NonposIntHoop) : (a * b).val = a.val + b.val := rfl

@[simp, grind =] theorem val_imp (a b : NonposIntHoop) :
    (a ⇝ b).val = min 0 (b.val - a.val) := rfl

@[simp, grind =] theorem val_inf (a b : NonposIntHoop) : (a ⊓ b).val = min a.val b.val := rfl

@[simp, grind =] theorem le_iff_val_le {a b : NonposIntHoop} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

/-- Multiplication in `NonposIntHoop` is cancellative. -/
instance instIsCancelMul : IsCancelMul NonposIntHoop where
  mul_left_cancel _ _ _ h := ext <| by have hv := congrArg val h; rw [val_mul, val_mul] at hv; omega
  mul_right_cancel _ _ _ h := ext <| by
    have hv := congrArg val h; rw [val_mul, val_mul] at hv; omega

/-- `NonposIntHoop` is infinite via `n ↦ -n` for `n : ℕ`. -/
instance instInfinite : Infinite NonposIntHoop :=
  Infinite.of_injective (fun n : ℕ ↦ mk (-(n : ℤ)) (by omega)) fun _ _ h ↦ by
    have hv := congrArg val h; rw [val_mk, val_mk] at hv; omega
end NonposIntHoop

/-- The only idempotent element of `NonposIntHoop` is the multiplicative identity `1` (`0 : ℤ`). -/
theorem Hoop.idempotents_nonposIntHoop : Hoop.idempotents NonposIntHoop = {1} := by
  ext a; rw [Hoop.mem_idempotents_iff, Set.mem_singleton_iff, NonposIntHoop.ext_iff,
    NonposIntHoop.ext_iff, NonposIntHoop.val_mul, NonposIntHoop.val_one]; omega

/-- The hoop `NonposIntHoop` has no least element (`⊥`). -/
theorem not_exists_bot_nonposIntHoop : ¬ ∃ b : NonposIntHoop, ∀ x : NonposIntHoop, b ≤ x := by
  rintro ⟨b, hb⟩; have h := hb (NonposIntHoop.mk (b.val - 1) (by have := b.val_nonpos; omega))
  rw [NonposIntHoop.le_iff_val_le, NonposIntHoop.val_mk] at h; omega
end CanonicalInstances

/-! ### Bundled Hoop Homomorphisms (`HoopHom`) and Isomorphisms (`HoopEquiv`) -/

section Morphisms
open scoped Hoop
/-- Bundled hoop homomorphism `f : A → B` preserving `*`, `⇝`, and `1`. -/
structure HoopHom (A B : Type*) [Hoop A] [Hoop B] where
  /-- Underlying function of a hoop homomorphism. -/
  toFun : A → B
  /-- Preservation of hoop multiplication: `f (x * y) = f x * f y`. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Preservation of hoop residuation: `f (x ⇝ y) = f x ⇝ f y`. -/
  map_imp' : ∀ x y : A, toFun (x ⇝ y) = (toFun x ⇝ toFun y)
  /-- Preservation of the multiplicative identity: `f 1 = 1`. -/
  map_one' : toFun 1 = 1
/-- Scoped notation `A →ₕ B` for bundled hoop homomorphisms `HoopHom A B`. -/
scoped[PaperLib.Hoop] infixr:25 " →ₕ " => PaperLib.HoopHom

namespace HoopHom

/-- Construct a `HoopHom` from a map preserving `*` and `⇝` (`f 1 = 1` follows automatically). -/
@[expose] def mk' {A B : Type*} [Hoop A] [Hoop B] (f : A → B)
    (hmul : ∀ x y : A, f (x * y) = f x * f y)
    (himp : ∀ x y : A, f (x ⇝ y) = (f x ⇝ f y)) : A →ₕ B where
  toFun := f; map_mul' := hmul; map_imp' := himp
  map_one' := by rw [← Hoop.imp_self (1 : A), himp, Hoop.imp_self]

/-- Function coercion for bundled hoop homomorphisms `A →ₕ B`. -/
instance instFunLike {A B : Type*} [Hoop A] [Hoop B] : FunLike (A →ₕ B) A B where
  coe := toFun; coe_injective f g h := by cases f; cases g; congr

section BasicHoopHom
variable {A B C : Type*} [Hoop A] [Hoop B] [Hoop C]
/-- Extensionality for hoop homomorphisms: two homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : A →ₕ B} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Definitional coercion of `HoopHom.mk'`. -/
theorem mk'_def (f : A → B) (hmul : ∀ x y : A, f (x * y) = f x * f y)
    (himp : ∀ x y : A, f (x ⇝ y) = (f x ⇝ f y)) : ⇑(mk' f hmul himp) = f := rfl

@[simp, grind =] theorem toFun_eq_coe (f : A →ₕ B) : f.toFun = ⇑f := rfl

@[simp, grind =] theorem mk_apply (f : A → B) (hmul : ∀ x y, f (x * y) = f x * f y)
    (himp : ∀ x y, f (x ⇝ y) = (f x ⇝ f y)) (hone : f 1 = 1) (x : A) :
    (mk f hmul himp hone) x = f x := rfl

@[simp, grind =] theorem mk'_apply (f : A → B) (hmul : ∀ x y, f (x * y) = f x * f y)
    (himp : ∀ x y, f (x ⇝ y) = (f x ⇝ f y)) (x : A) : mk' f hmul himp x = f x := rfl

@[simp, grind =] theorem map_one (f : A →ₕ B) : f 1 = 1 := f.map_one'

@[simp, grind =] theorem map_mul (f : A →ₕ B) (x y : A) : f (x * y) = f x * f y := f.map_mul' x y

@[simp, grind =] theorem map_imp (f : A →ₕ B) (x y : A) :
    f (x ⇝ y) = (f x ⇝ f y) := f.map_imp' x y

@[simp, grind =] theorem map_top (f : A →ₕ B) : f ⊤ = ⊤ := by
  rw [Hoop.top_eq_one, f.map_one, ← Hoop.top_eq_one]

@[simp, grind =] theorem map_inf (f : A →ₕ B) (x y : A) : f (x ⊓ y) = f x ⊓ f y := by
  rw [Hoop.inf_eq_mul_imp, f.map_mul, f.map_imp, ← Hoop.inf_eq_mul_imp]

@[simp, grind =] theorem map_pow (f : A →ₕ B) (x : A) (n : ℕ) : f (x ^ n) = f x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, f.map_one]
  | succ n ih => rw [pow_succ, pow_succ, f.map_mul, ih]

/-- Every hoop homomorphism is monotone with respect to the natural order `≤`. -/
theorem monotone (f : A →ₕ B) : Monotone f := fun x y hxy ↦ by
  rw [Hoop.le_iff_imp_eq_one, ← f.map_imp, Hoop.le_iff_imp_eq_one.mp hxy, f.map_one]

/-- Underlying monoid homomorphism `A →* B` of a hoop homomorphism. -/
@[expose] def toMonoidHom (f : A →ₕ B) : A →* B := ⟨⟨f, f.map_one⟩, f.map_mul⟩

/-- Definitional expansion of `HoopHom.toMonoidHom`. -/
theorem toMonoidHom_def (f : A →ₕ B) : f.toMonoidHom = ⟨⟨f, f.map_one⟩, f.map_mul⟩ := rfl

@[simp, grind =] theorem toMonoidHom_apply (f : A →ₕ B) (x : A) : f.toMonoidHom x = f x := rfl

variable (A) in
/-- Identity hoop homomorphism on `A`. -/
@[expose] def id : A →ₕ A := ⟨_root_.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

/-- Definitional expansion of `HoopHom.id A`. -/
theorem id_def : HoopHom.id A = ⟨_root_.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩ := rfl

@[simp, grind =] theorem id_apply (x : A) : HoopHom.id A x = x := rfl

/-- Composition `g.comp f` of hoop homomorphisms. -/
@[expose] def comp (g : B →ₕ C) (f : A →ₕ B) : A →ₕ C where
  toFun x := g (f x); map_mul' x y := by rw [f.map_mul, g.map_mul]
  map_imp' x y := by rw [f.map_imp, g.map_imp]
  map_one' := by rw [f.map_one, g.map_one]

/-- Definitional coercion of `g.comp f`. -/
theorem comp_def (g : B →ₕ C) (f : A →ₕ B) : ⇑(g.comp f) = g ∘ f := rfl

@[simp, grind =] theorem comp_apply (g : B →ₕ C) (f : A →ₕ B) (x : A) : g.comp f x = g (f x) := rfl

@[simp, grind =] theorem id_comp (f : A →ₕ B) : (HoopHom.id B).comp f = f := ext fun _ ↦ rfl

@[simp, grind =] theorem comp_id (f : A →ₕ B) : f.comp (HoopHom.id A) = f := ext fun _ ↦ rfl

/-- Associativity of hoop homomorphism composition. -/
theorem comp_assoc {D : Type*} [Hoop D] (h : C →ₕ D) (g : B →ₕ C) (f : A →ₕ B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

variable (A B) in
/-- First coordinate projection `A × B →ₕ A` on a product of hoops. -/
@[expose] def fst : A × B →ₕ A := ⟨Prod.fst, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

/-- Definitional coercion of `HoopHom.fst A B`. -/
theorem fst_def : ⇑(fst A B) = Prod.fst := rfl

@[simp, grind =] theorem fst_apply (p : A × B) : fst A B p = p.1 := rfl

variable (A B) in
/-- Second coordinate projection `A × B →ₕ B` on a product of hoops. -/
@[expose] def snd : A × B →ₕ B := ⟨Prod.snd, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

/-- Definitional coercion of `HoopHom.snd A B`. -/
theorem snd_def : ⇑(snd A B) = Prod.snd := rfl

@[simp, grind =] theorem snd_apply (p : A × B) : snd A B p = p.2 := rfl

/-- Universal binary product pairing homomorphism `C →ₕ A × B`. -/
@[expose] def prod (f : C →ₕ A) (g : C →ₕ B) : C →ₕ A × B where
  toFun c := (f c, g c); map_mul' x y := Prod.ext (f.map_mul x y) (g.map_mul x y)
  map_imp' x y := Prod.ext (f.map_imp x y) (g.map_imp x y); map_one' := Prod.ext f.map_one g.map_one

/-- Definitional coercion of `f.prod g`. -/
theorem prod_def (f : C →ₕ A) (g : C →ₕ B) : ⇑(f.prod g) = fun c ↦ (f c, g c) := rfl

@[simp, grind =] theorem prod_apply (f : C →ₕ A) (g : C →ₕ B) (c : C) :
    f.prod g c = (f c, g c) := rfl

@[simp, grind =] theorem fst_comp_prod (f : C →ₕ A) (g : C →ₕ B) :
    (fst A B).comp (f.prod g) = f := ext fun _ ↦ rfl

@[simp, grind =] theorem snd_comp_prod (f : C →ₕ A) (g : C →ₕ B) :
    (snd A B).comp (f.prod g) = g := ext fun _ ↦ rfl

/-- Unique terminal hoop homomorphism `A →ₕ PUnit`. -/
@[expose] def toPUnit : A →ₕ PUnit := ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

/-- Definitional coercion of `HoopHom.toPUnit`. -/
theorem toPUnit_def : ⇑(toPUnit : A →ₕ PUnit) = fun _ ↦ PUnit.unit := rfl

@[simp, grind =] theorem toPUnit_apply (x : A) : toPUnit x = PUnit.unit := rfl

/-- Unique initial hoop homomorphism `PUnit →ₕ A` sending `PUnit.unit` to `1`. -/
@[expose] def fromPUnit : PUnit →ₕ A :=
  ⟨fun _ ↦ 1, fun _ _ ↦ (mul_one 1).symm, fun _ _ ↦ (Hoop.imp_self (1 : A)).symm, rfl⟩

/-- Definitional coercion of `HoopHom.fromPUnit`. -/
theorem fromPUnit_def : ⇑(fromPUnit : PUnit →ₕ A) = fun _ ↦ (1 : A) := rfl

@[simp, grind =] theorem fromPUnit_apply (u : PUnit) : (fromPUnit u : A) = 1 := rfl
end BasicHoopHom

/-- Coordinate projection `(∀ j, A j) →ₕ A i` on an indexed product of hoops. -/
@[expose] def proj {ι : Type*} (A : ι → Type*) [∀ j, Hoop (A j)] (i : ι) : (∀ j, A j) →ₕ A i :=
  ⟨fun f ↦ f i, fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩

@[simp, grind =] theorem proj_apply {ι : Type*} {A : ι → Type*} [∀ j, Hoop (A j)] (i : ι)
    (f : ∀ j, A j) : proj A i f = f i := rfl

/-- Universal indexed pairing homomorphism `C →ₕ ∀ i, A i`. -/
@[expose] def pi {ι : Type*} {A : ι → Type*} [∀ j, Hoop (A j)] {C : Type*} [Hoop C]
    (f : ∀ i, C →ₕ A i) : C →ₕ ∀ i, A i :=
  ⟨fun c i ↦ f i c, fun x y ↦ funext fun i ↦ (f i).map_mul x y,
    fun x y ↦ funext fun i ↦ (f i).map_imp x y, funext fun i ↦ (f i).map_one⟩

@[simp, grind =] theorem pi_apply {ι : Type*} {A : ι → Type*} [∀ j, Hoop (A j)] {C : Type*}
    [Hoop C] (f : ∀ i, C →ₕ A i) (c : C) (i : ι) : pi f c i = f i c := rfl

/-- Non-vacuity witness: `Bool × Bool →ₕ Bool` has distinct projections `fst` and `snd`. -/
scoped instance instNontrivialProdBool : Nontrivial (Bool × Bool →ₕ Bool) where
  exists_pair_ne := ⟨fst Bool Bool, snd Bool Bool, fun h ↦ by
    have hv := DFunLike.congr_fun h (true, false); cases hv⟩
end HoopHom

/-- Bundled hoop isomorphism `e : A ≃ B` preserving multiplication `*` and residuation `⇝`. -/
structure HoopEquiv (A B : Type*) [Hoop A] [Hoop B] extends A ≃ B where
  /-- Preservation of hoop multiplication: `e (x * y) = e x * e y`. -/
  map_mul' : ∀ x y : A, toFun (x * y) = toFun x * toFun y
  /-- Preservation of hoop residuation: `e (x ⇝ y) = e x ⇝ e y`. -/
  map_imp' : ∀ x y : A, toFun (x ⇝ y) = (toFun x ⇝ toFun y)
/-- Underlying bijection `A ≃ B` of a `HoopEquiv`. -/
add_decl_doc HoopEquiv.toEquiv
/-- Scoped notation `A ≃ₕ B` for bundled hoop isomorphisms `HoopEquiv A B`. -/
scoped[PaperLib.Hoop] infixl:25 " ≃ₕ " => PaperLib.HoopEquiv

namespace HoopEquiv
/-- `EquivLike` coercion for bundled hoop isomorphisms `A ≃ₕ B`. -/
instance instEquivLike {A B : Type*} [Hoop A] [Hoop B] : EquivLike (A ≃ₕ B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' | ⟨⟨_, _, _, _⟩, _, _⟩, ⟨⟨_, _, _, _⟩, _, _⟩, rfl, rfl => rfl

variable {A B C : Type*} [Hoop A] [Hoop B] [Hoop C]
/-- Extensionality for hoop isomorphisms: two isomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : A ≃ₕ B} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Underlying hoop homomorphism `A →ₕ B` of a `HoopEquiv`. -/
@[expose] def toHoopHom (e : A ≃ₕ B) : A →ₕ B := HoopHom.mk' e e.map_mul' e.map_imp'

/-- Definitional expansion of `HoopEquiv.toHoopHom`. -/
theorem toHoopHom_def (e : A ≃ₕ B) : e.toHoopHom = HoopHom.mk' e e.map_mul' e.map_imp' := rfl

@[simp, grind =] theorem coe_toEquiv (e : A ≃ₕ B) : ⇑e.toEquiv = ⇑e := rfl

@[simp, grind =] theorem coe_toHoopHom (e : A ≃ₕ B) : ⇑e.toHoopHom = ⇑e := rfl

@[simp, grind =] theorem toHoopHom_apply (e : A ≃ₕ B) (x : A) : e.toHoopHom x = e x := rfl

@[simp, grind =] theorem map_one (e : A ≃ₕ B) : e 1 = 1 := e.toHoopHom.map_one

@[simp, grind =] theorem map_mul (e : A ≃ₕ B) (x y : A) : e (x * y) = e x * e y := e.map_mul' x y

@[simp, grind =] theorem map_imp (e : A ≃ₕ B) (x y : A) :
    e (x ⇝ y) = (e x ⇝ e y) := e.map_imp' x y

@[simp, grind =] theorem map_top (e : A ≃ₕ B) : e ⊤ = ⊤ := e.toHoopHom.map_top

@[simp, grind =] theorem map_inf (e : A ≃ₕ B) (x y : A) :
    e (x ⊓ y) = e x ⊓ e y := e.toHoopHom.map_inf x y

@[simp, grind =] theorem map_pow (e : A ≃ₕ B) (x : A) (n : ℕ) :
    e (x ^ n) = e x ^ n := e.toHoopHom.map_pow x n

@[simp, grind =] theorem map_le_map_iff (e : A ≃ₕ B) {x y : A} : e x ≤ e y ↔ x ≤ y := by
  rw [Hoop.le_iff_imp_eq_one, Hoop.le_iff_imp_eq_one, ← e.map_imp, ← e.map_one]
  exact (EquivLike.injective e).eq_iff

/-- Underlying order isomorphism `A ≃o B` of a `HoopEquiv`. -/
@[expose] def toOrderIso (e : A ≃ₕ B) : A ≃o B := ⟨e.toEquiv, e.map_le_map_iff⟩

/-- Definitional expansion of `HoopEquiv.toOrderIso`. -/
theorem toOrderIso_def (e : A ≃ₕ B) : e.toOrderIso = ⟨e.toEquiv, e.map_le_map_iff⟩ := rfl

@[simp, grind =] theorem toOrderIso_apply (e : A ≃ₕ B) (x : A) : e.toOrderIso x = e x := rfl

/-- Underlying multiplicative isomorphism `A ≃* B` of a `HoopEquiv`. -/
@[expose] def toMulEquiv (e : A ≃ₕ B) : A ≃* B := ⟨e.toEquiv, e.map_mul'⟩

/-- Definitional expansion of `HoopEquiv.toMulEquiv`. -/
theorem toMulEquiv_def (e : A ≃ₕ B) : e.toMulEquiv = ⟨e.toEquiv, e.map_mul'⟩ := rfl

@[simp, grind =] theorem toMulEquiv_apply (e : A ≃ₕ B) (x : A) : e.toMulEquiv x = e x := rfl

variable (A) in
/-- Identity hoop isomorphism on `A`. -/
@[expose] def refl : A ≃ₕ A := ⟨Equiv.refl A, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Definitional expansion of `HoopEquiv.refl A`. -/
theorem refl_def : HoopEquiv.refl A = ⟨Equiv.refl A, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem refl_apply (x : A) : HoopEquiv.refl A x = x := rfl

/-- Inverse of a hoop isomorphism `e : A ≃ₕ B`; the inverse bijection preserves `*` and `⇝`. -/
@[expose] def symm (e : A ≃ₕ B) : B ≃ₕ A where
  toEquiv := e.toEquiv.symm
  map_mul' x y := (EquivLike.injective e) <| by
    change e (e.toEquiv.symm (x * y)) = e (e.toEquiv.symm x * e.toEquiv.symm y); rw [e.map_mul]
    exact (e.right_inv (x * y)).trans (congrArg₂ (· * ·) (e.right_inv x) (e.right_inv y)).symm
  map_imp' x y := (EquivLike.injective e) <| by
    change e (e.toEquiv.symm (x ⇝ y)) = e (e.toEquiv.symm x ⇝ e.toEquiv.symm y); rw [e.map_imp]
    exact (e.right_inv (x ⇝ y)).trans (congrArg₂ (· ⇝ ·) (e.right_inv x) (e.right_inv y)).symm

@[simp, grind =] theorem symm_symm (e : A ≃ₕ B) : e.symm.symm = e := ext fun _ ↦ rfl

@[simp, grind =] theorem symm_apply_apply (e : A ≃ₕ B) (x : A) : e.symm (e x) = x := e.left_inv x

@[simp, grind =] theorem apply_symm_apply (e : A ≃ₕ B) (y : B) : e (e.symm y) = y := e.right_inv y

@[simp, grind =] theorem toOrderIso_symm_apply (e : A ≃ₕ B) (y : B) :
    e.toOrderIso.symm y = e.symm y := rfl

/-- Composition `e₁.trans e₂` of hoop isomorphisms. -/
@[expose] def trans (e₁ : A ≃ₕ B) (e₂ : B ≃ₕ C) : A ≃ₕ C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv; map_mul' x y := by dsimp; rw [e₁.map_mul, e₂.map_mul]
  map_imp' x y := by dsimp; rw [e₁.map_imp, e₂.map_imp]

/-- Definitional coercion of `e₁.trans e₂`. -/
theorem trans_def (e₁ : A ≃ₕ B) (e₂ : B ≃ₕ C) : ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

@[simp, grind =] theorem trans_apply (e₁ : A ≃ₕ B) (e₂ : B ≃ₕ C) (x : A) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp, grind =] theorem toHoopHom_refl : (HoopEquiv.refl A).toHoopHom = HoopHom.id A := rfl

@[simp, grind =] theorem toHoopHom_trans (e₁ : A ≃ₕ B) (e₂ : B ≃ₕ C) :
    (e₁.trans e₂).toHoopHom = e₂.toHoopHom.comp e₁.toHoopHom := rfl

@[simp, grind =] theorem symm_comp_toHoopHom (e : A ≃ₕ B) :
    e.symm.toHoopHom.comp e.toHoopHom = HoopHom.id A := HoopHom.ext e.symm_apply_apply

@[simp, grind =] theorem toHoopHom_comp_symm (e : A ≃ₕ B) :
    e.toHoopHom.comp e.symm.toHoopHom = HoopHom.id B := HoopHom.ext e.apply_symm_apply

/-- Promote a bijective hoop homomorphism `f : A →ₕ B` to a bundled hoop isomorphism `A ≃ₕ B`. -/
@[expose] noncomputable def ofBijective (f : A →ₕ B) (hf : Function.Bijective f) : A ≃ₕ B :=
  ⟨Equiv.ofBijective f hf, f.map_mul, f.map_imp⟩

/-- Definitional coercion of `HoopEquiv.ofBijective`. -/
theorem ofBijective_def (f : A →ₕ B) (hf : Function.Bijective f) : ⇑(ofBijective f hf) = ⇑f := rfl

@[simp, grind =] theorem coe_ofBijective (f : A →ₕ B) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = ⇑f := rfl

@[simp, grind =] theorem ofBijective_apply (f : A →ₕ B) (hf : Function.Bijective f) (x : A) :
    ofBijective f hf x = f x := rfl

@[simp, grind =] theorem toHoopHom_ofBijective (f : A →ₕ B) (hf : Function.Bijective f) :
    (ofBijective f hf).toHoopHom = f := HoopHom.ext fun _ ↦ rfl

@[simp, grind =] theorem map_bot [OrderBot A] [OrderBot B] (e : A ≃ₕ B) : e ⊥ = ⊥ :=
  le_antisymm (by rw [← e.apply_symm_apply ⊥, e.map_le_map_iff]; exact bot_le) bot_le

/-- Every hoop isomorphism preserves least upper bounds of arbitrary subsets. -/
theorem map_isLUB (e : A ≃ₕ B) {s : Set A} {w : A} (h : IsLUB s w) : IsLUB (e '' s) (e w) :=
  ⟨by rintro _ ⟨a, ha, rfl⟩; exact e.map_le_map_iff.mpr (h.1 ha),
   fun b hb ↦ by
    rw [← e.apply_symm_apply b, e.map_le_map_iff]
    exact h.2 fun a ha ↦ e.map_le_map_iff.mp ((e.apply_symm_apply b).symm ▸ hb ⟨a, ha, rfl⟩)⟩

/-- Every hoop isomorphism preserves binary least upper bounds `{x, y}`. -/
theorem map_isLUB_pair (e : A ≃ₕ B) {x y w : A} (h : IsLUB {x, y} w) : IsLUB {e x, e y} (e w) := by
  simpa only [Set.image_pair] using e.map_isLUB h

/-- Non-vacuity witness: `Bool × Bool ≃ₕ Bool × Bool` has distinct automorphisms `refl` and swap. -/
scoped instance instNontrivialProdBool : Nontrivial (Bool × Bool ≃ₕ Bool × Bool) where
  exists_pair_ne := ⟨HoopEquiv.refl (Bool × Bool),
    ⟨Equiv.prodComm Bool Bool, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
    fun h ↦ by have hv := congrArg Prod.fst (DFunLike.congr_fun h (true, false)); cases hv⟩
end HoopEquiv
end Morphisms

end PaperLib
