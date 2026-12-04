module

public import PaperLib.Logic.Propositional.BasicLogic.Defs

import Mathlib.Algebra.Group.Ext

/-!
# Basic Hoops, Equational Axiomatization, Subreducts, and the Lifting Functor

This module develops the algebraic and order-theoretic foundations of basic hoops (`BasicHoop`):
`0`-free integral commutative residuated lattices satisfying divisibility `a ⊓ b = a * (a ↠ b)` and
prelinearity `(a ↠ b) ⊔ (b ↠ a) = 1`. Basic hoops form the algebraic semantics of the `0`-free
implication-conjunction fragment of Hájek's Basic Logic and coincide up to isomorphism with the
`0`-free subreducts of BL-algebras.

We establish the complete residuation, inverse-divisibility (`a ≤ b ↔ ∃ c, a = b * c`), and lattice
distributivity calculus of basic hoops, prove the purely equational hoop axiomatization
(`BasicHoop.ofHoopAxioms`), bridge `BasicHoop` to `DistribLattice`, `CommResiduatedLattice`, and
`BLAlgebra` (`BLAlgebra.toBasicHoop` and `BasicHoop.toBLAlgebraOfLeast`), provide canonical
instances on `PUnit`, binary and indexed products, `ULift`, and the unbounded non-positive integers
`ResiduatedLattice.NonposIntRL`, define bundled hoop homomorphisms (`BasicHoop.Hom`),
isomorphisms (`BasicHoop.Equiv`), subhoops (`Subhoop`), and `0`-free subreducts
(`BLAlgebra.ZeroFreeSubreduct`), and construct the ordinal-sum lifting `BasicHoop.Lifting H`
(`0 ⊕ H`) embedding any basic hoop as the nonzero `0`-free subreduct of a BL-algebra.

## Main declarations

- `PaperLib.BasicHoop`, `PaperLib.BasicHoop.ext`, `PaperLib.BasicHoop.ofHoopAxioms`: typeclass of
  basic hoops, extensionality from order and multiplication, and construction from pure
  `{1, *, ↠}` hoop equations.
- `PaperLib.BasicHoop.le_iff_exists_mul`, `PaperLib.BasicHoop.le_iff_dvd`,
  `PaperLib.BasicHoop.inf_sup_left'`, `PaperLib.BasicHoop.toDistribLattice`,
  `PaperLib.BasicHoop.toCommResiduatedLattice`, `PaperLib.BLAlgebra.toBasicHoop`,
  `PaperLib.BasicHoop.toBLAlgebraOfLeast`: divisibility characterization of the hoop order,
  distributivity, and bridges to residuated lattices and BL-algebras.
- `PaperLib.PUnit.instBasicHoop`, `PaperLib.Prod.instBasicHoop`, `PaperLib.Pi.instBasicHoop`,
  `PaperLib.ULift.instBasicHoop`, `PaperLib.ResiduatedLattice.NonposIntRL.toBasicHoop`: canonical
  product, lift, and unbounded integer-cone basic hoops.
- `PaperLib.BasicHoop.Hom`, `PaperLib.BasicHoop.Equiv`, `PaperLib.Subhoop`,
  `PaperLib.BLAlgebra.ZeroFreeSubreduct`, `PaperLib.BLAlgebra.fullZeroFreeSubreduct`: bundled hoop
  morphisms, subhoops, and `0`-free subreducts of BL-algebras.
- `PaperLib.BasicHoop.Lifting`, `PaperLib.BasicHoop.Lifting.instBLAlgebra`,
  `PaperLib.BasicHoop.Lifting.ofHom`, `PaperLib.BasicHoop.Lifting.rangeSubreduct`,
  `PaperLib.BasicHoop.Lifting.equivRangeSubreduct`: adjoining a new least element `0` to any basic
  hoop `H` to obtain a `BLAlgebra` in which `H` embeds as a `0`-free subreduct.

## References

* W. J. Blok and I. M. A. Ferreirim, *On the structure of hoops*, Algebra Universalis **43**
  (2000), 233–257, doi:10.1007/s000120050156.
* P. Aglianò and F. Montagna, *Varieties of BL-algebras I: general properties*, Journal of Pure
  and Applied Algebra **181** (2003), 105–129, doi:10.1016/s0022-4049(02)00329-8.
* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics **151**, Elsevier
  (2007), doi:10.1016/s0049-237x(07)x8002-9.
* U. Höhle, *Metamathematics of fuzzy logic* (review/exposition), Fuzzy Sets and Systems **132**
  (2002), doi:10.1016/s0165-0114(02)00356-1.
-/

public section

namespace PaperLib

section CoreBasicHoop

/-- A basic hoop `(H, ⊓, ⊔, *, ↠, 1)` is a lattice with greatest element `⊤ = 1` and a commutative
monoid equipped with a residuation operation `resid` (`↠`) satisfying the Galois adjunction,
divisibility, and prelinearity. -/
class BasicHoop (H : Type*) where
  /-- Underlying `Lattice` structure. -/
  toLattice : Lattice H := by infer_instance
  /-- Underlying `OrderTop` structure. -/
  toOrderTop : @OrderTop H toLattice.toPartialOrder.toLE := by infer_instance
  /-- Underlying `CommMonoid` structure. -/
  toCommMonoid : CommMonoid H := by infer_instance
  /-- The multiplicative identity `1` coincides with the greatest element `⊤` of the lattice. -/
  one_eq_top :
    @Eq H
      (@OfNat.ofNat H (nat_lit 1) (@One.toOfNat1 H (@Monoid.toOne H toCommMonoid.toMonoid)))
      (@Top.top H toOrderTop.toTop)
  /-- The residuation operation `↠` on `H`. -/
  resid : H → H → H
  /-- Adjointness of multiplication and residuation: `c ≤ a ↠ b ↔ c * a ≤ b`. -/
  le_resid_iff : ∀ a b c : H,
    @LE.le H toLattice.toPartialOrder.toLE c (resid a b) ↔
      @LE.le H toLattice.toPartialOrder.toLE
        (@HMul.hMul H H H (@instHMul H toCommMonoid.toMul) c a) b
  /-- Divisibility: `a ⊓ b = a * (a ↠ b)` for all `a, b ∈ H`. -/
  inf_eq_mul_resid : ∀ a b : H,
    @Min.min H toLattice.toMin a b =
      @HMul.hMul H H H (@instHMul H toCommMonoid.toMul) a (resid a b)
  /-- Prelinearity: `(a ↠ b) ⊔ (b ↠ a) = 1` for all `a, b ∈ H`. -/
  resid_sup_resid : ∀ a b : H,
    @Max.max H toLattice.toMax (resid a b) (resid b a) =
      @OfNat.ofNat H (nat_lit 1) (@One.toOfNat1 H (@Monoid.toOne H toCommMonoid.toMonoid))

/-- Underlying `Lattice` of a `BasicHoop` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instLatticeOfBasicHoop {H : Type*} [h : BasicHoop H] :
    Lattice H :=
  h.toLattice

/-- Underlying `OrderTop` of a `BasicHoop` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instOrderTopOfBasicHoop {H : Type*} [h : BasicHoop H] :
    OrderTop H :=
  h.toOrderTop

/-- Underlying `CommMonoid` of a `BasicHoop` (scoped to `PaperLib`). -/
scoped instance (priority := 100) instCommMonoidOfBasicHoop {H : Type*} [h : BasicHoop H] :
    CommMonoid H :=
  h.toCommMonoid

namespace BasicHoop

/-- Scoped infix notation `↠` for `BasicHoop.resid`. -/
scoped infixr:60 " ↠ " => BasicHoop.resid

/-- Two `BasicHoop` structures on the same carrier `H` are equal whenever they induce the same
lattice order `≤` and the same monoid multiplication `*`. -/
@[ext]
theorem ext {H : Type*} {B₁ B₂ : BasicHoop H}
    (hle : ∀ a b : H, B₁.toLattice.le a b ↔ B₂.toLattice.le a b)
    (hmul : ∀ a b : H, B₁.toCommMonoid.mul a b = B₂.toCommMonoid.mul a b) : B₁ = B₂ := by
  have hlat : B₁.toLattice = B₂.toLattice := Lattice.ext hle
  cases B₁ with | @mk lat₁ top₁ mon₁ _ res₁ hres₁ _ _ =>
  cases B₂ with | @mk lat₂ top₂ mon₂ _ res₂ hres₂ _ _ =>
  dsimp only at hlat hmul
  subst hlat
  let _ := lat₁.toPartialOrder
  cases top₁ with | @mk t₁ ht₁ =>
  cases top₂ with | @mk t₂ ht₂ =>
  cases t₁ with | mk topVal₁ =>
  cases t₂ with | mk topVal₂ =>
  have htopVal : topVal₁ = topVal₂ := le_antisymm (ht₂ topVal₁) (ht₁ topVal₂)
  subst htopVal
  have hmon : mon₁ = mon₂ := CommMonoid.ext (funext fun a ↦ funext fun b ↦ hmul a b)
  subst hmon
  have hres : res₁ = res₂ := funext fun a ↦ funext fun b ↦
    le_antisymm
      ((hres₂ a b (res₁ a b)).mpr ((hres₁ a b (res₁ a b)).mp le_rfl))
      ((hres₁ a b (res₂ a b)).mpr ((hres₂ a b (res₂ a b)).mp le_rfl))
  subst hres; rfl

section Identities

variable {H : Type*} [BasicHoop H]

/-- In a basic hoop, `1` is the greatest element: `a ≤ 1` for all `a ∈ H`. -/
@[simp] lemma le_one (a : H) : a ≤ 1 := by rw [one_eq_top]; exact le_top

/-- In a basic hoop, `1 ≤ a` if and only if `a = 1`. -/
@[simp, grind =] lemma one_le_iff {a : H} : 1 ≤ a ↔ a = 1 :=
  ⟨fun h ↦ le_antisymm (le_one a) h, fun h ↦ h ▸ le_rfl⟩

/-- Right multiplication `(· * a)` and residuation `(a ↠ ·)` form a Galois connection on `H`. -/
theorem galoisConnection_mul_resid (a : H) : GaloisConnection (· * a) (a ↠ ·) :=
  fun c b ↦ (le_resid_iff a b c).symm

/-- Evaluation inequality `a * (a ↠ b) ≤ b` for residuation in a basic hoop. -/
lemma mul_resid_le (a b : H) : a * (a ↠ b) ≤ b := by rw [mul_comm, ← le_resid_iff]
/-- Adjoint evaluation inequality `(a ↠ b) * a ≤ b` in a basic hoop. -/
lemma resid_mul_le (a b : H) : (a ↠ b) * a ≤ b := (le_resid_iff a b (a ↠ b)).mp le_rfl
/-- Unit inequality `a ≤ b ↠ (a * b)` of residuation in a basic hoop. -/
lemma le_resid_mul (a b : H) : a ≤ b ↠ (a * b) := (le_resid_iff b (a * b) a).mpr le_rfl
/-- Commuted unit inequality `a ≤ b ↠ (b * a)` of residuation in a basic hoop. -/
lemma le_resid_mul' (a b : H) : a ≤ b ↠ (b * a) := by rw [mul_comm]; exact le_resid_mul a b
/-- In a basic hoop, `a ≤ b` if and only if `a ↠ b = 1`. -/
lemma le_iff_resid_eq_one {a b : H} : a ≤ b ↔ a ↠ b = 1 := by
  rw [← one_le_iff, le_resid_iff, one_mul]
lemma resid_eq_one_iff {a b : H} : a ↠ b = 1 ↔ a ≤ b := le_iff_resid_eq_one.symm
/-- Multiplication is monotone in the first argument: `a ≤ b → a * c ≤ b * c`. -/
lemma mul_le_mul_right {a b : H} (h : a ≤ b) (c : H) : a * c ≤ b * c :=
  (le_resid_iff c (b * c) a).mp (le_trans h (le_resid_mul b c))
/-- Multiplication is monotone in the second argument: `a ≤ b → c * a ≤ c * b`. -/
lemma mul_le_mul_left {a b : H} (h : a ≤ b) (c : H) : c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]; exact mul_le_mul_right h c
/-- Multiplication is monotone in both arguments: `a ≤ b → c ≤ d → a * c ≤ b * d`. -/
lemma mul_le_mul {a b c d : H} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  le_trans (mul_le_mul_right hab c) (mul_le_mul_left hcd b)
/-- Residuation is monotone in its second argument: `a ≤ b → c ↠ a ≤ c ↠ b`. -/
lemma resid_le_resid_right {a b : H} (h : a ≤ b) (c : H) : c ↠ a ≤ c ↠ b :=
  (le_resid_iff c b (c ↠ a)).mpr (le_trans (resid_mul_le c a) h)
/-- Residuation is antitone in its first argument: `a ≤ b → b ↠ c ≤ a ↠ c`. -/
lemma resid_le_resid_left {a b : H} (h : a ≤ b) (c : H) : b ↠ c ≤ a ↠ c :=
  (le_resid_iff a c (b ↠ c)).mpr (le_trans (mul_le_mul_left h (b ↠ c)) (resid_mul_le b c))
/-- Multiplication in a basic hoop is bounded above by the first factor: `a * b ≤ a`. -/
lemma mul_le_left (a b : H) : a * b ≤ a := (mul_le_mul_left (le_one b) a).trans_eq (mul_one a)
/-- Multiplication in a basic hoop is bounded above by the second factor: `a * b ≤ b`. -/
lemma mul_le_right (a b : H) : a * b ≤ b := (mul_le_mul_right (le_one a) b).trans_eq (one_mul b)
/-- Multiplication in a basic hoop is bounded above by the lattice meet: `a * b ≤ a ⊓ b`. -/
lemma mul_le_inf (a b : H) : a * b ≤ a ⊓ b := le_inf (mul_le_left a b) (mul_le_right a b)
@[grind =]
lemma mul_eq_one_iff {a b : H} : a * b = 1 ↔ a = 1 ∧ b = 1 :=
  ⟨fun h ↦ ⟨one_le_iff.mp (h ▸ mul_le_left a b), one_le_iff.mp (h ▸ mul_le_right a b)⟩,
    fun ⟨ha, hb⟩ ↦ by rw [ha, hb, one_mul]⟩
/-- Every element in a basic hoop satisfies `a ≤ b ↠ a` for all `b ∈ H`. -/
lemma le_resid (a b : H) : a ≤ b ↠ a := (le_resid_iff b a a).mpr (mul_le_left a b)
/-- Commutativity of divisibility: `a * (a ↠ b) = b * (b ↠ a)`. -/
lemma mul_resid_comm (a b : H) : a * (a ↠ b) = b * (b ↠ a) := by
  rw [← inf_eq_mul_resid, ← inf_eq_mul_resid, inf_comm]
/-- In a basic hoop, if `a ≤ b`, then `b * (b ↠ a) = a`. -/
lemma mul_resid_eq_of_le {a b : H} (h : a ≤ b) : b * (b ↠ a) = a := by
  rw [← inf_eq_mul_resid, inf_eq_right.mpr h]
/-- In a basic hoop, if `m ≤ b`, then `(b ↠ m) * b = m`. -/
lemma resid_mul_eq_of_le {b m : H} (h : m ≤ b) : (b ↠ m) * b = m := by
  rw [mul_comm, mul_resid_eq_of_le h]
/-- Natural inverse-divisibility characterization of the lattice order in a basic hoop:
`a ≤ b` if and only if `a = b * c` for some `c ∈ H`. -/
theorem le_iff_exists_mul {a b : H} : a ≤ b ↔ ∃ c : H, a = b * c :=
  ⟨fun h ↦ ⟨b ↠ a, (mul_resid_eq_of_le h).symm⟩, fun ⟨c, hc⟩ ↦ hc ▸ mul_le_left b c⟩
/-- The lattice order on a basic hoop is dual to monoid divisibility: `a ≤ b ↔ b ∣ a`. -/
theorem le_iff_dvd {a b : H} : a ≤ b ↔ b ∣ a := le_iff_exists_mul
/-- Multiplication distributes over lattice join on the right: `(a ⊔ b) * c = (a * c) ⊔ (b * c)`. -/
lemma sup_mul (a b c : H) : (a ⊔ b) * c = (a * c) ⊔ (b * c) :=
  (galoisConnection_mul_resid c).l_sup
/-- Multiplication distributes over lattice join on the left: `a * (b ⊔ c) = (a * b) ⊔ (a * c)`. -/
lemma mul_sup (a b c : H) : a * (b ⊔ c) = (a * b) ⊔ (a * c) := by
  rw [mul_comm a (b ⊔ c), sup_mul, mul_comm b a, mul_comm c a]
/-- The underlying lattice of any basic hoop is distributive:
`a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)`. -/
theorem inf_sup_left' (a b c : H) : a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  apply le_antisymm _ le_inf_sup
  have hstep : ∀ x y : H, (a ⊓ (x ⊔ y)) * (x ↠ y) ≤ a ⊓ y := fun x y ↦ by
    refine le_inf ((mul_le_left _ _).trans inf_le_left) ?_
    calc
      (a ⊓ (x ⊔ y)) * (x ↠ y) ≤ (x ⊔ y) * (x ↠ y) := mul_le_mul_right inf_le_right (x ↠ y)
      _ = x * (x ↠ y) ⊔ y * (x ↠ y) := sup_mul x y (x ↠ y)
      _ ≤ y := sup_le (mul_resid_le x y) (mul_le_left y (x ↠ y))
  calc
    a ⊓ (b ⊔ c) = (a ⊓ (b ⊔ c)) * ((b ↠ c) ⊔ (c ↠ b)) := by rw [resid_sup_resid, mul_one]
    _ = (a ⊓ (b ⊔ c)) * (b ↠ c) ⊔ (a ⊓ (c ⊔ b)) * (c ↠ b) := by rw [mul_sup, sup_comm b c]
    _ ≤ (a ⊓ c) ⊔ (a ⊓ b) := sup_le_sup (hstep b c) (hstep c b)
    _ = (a ⊓ b) ⊔ (a ⊓ c) := sup_comm (a ⊓ c) (a ⊓ b)

variable (H) in
/-- Every basic hoop has a distributive underlying lattice, sharing its `Lattice` structure
definitionally. -/
@[expose, instance_reducible]
def toDistribLattice : DistribLattice H :=
  DistribLattice.ofInfSupLe fun a b c ↦ (inf_sup_left' a b c).le

/-- Join distributes over meet on the left in any basic hoop: `a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c)`. -/
lemma sup_inf_left' (a b c : H) : a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c) :=
  @sup_inf_left H (toDistribLattice H) a b c

variable (H) in
/-- Every basic hoop is a commutative residuated lattice with `a ⇨ b = a ↠ b`, sharing its
`Lattice` and `CommMonoid` structures definitionally. -/
@[expose, instance_reducible]
def toCommResiduatedLattice : CommResiduatedLattice H where
  himp := resid
  mul_le_iff_le_himp {a b c} := by rw [mul_comm, ← le_resid_iff]

@[simp, grind =]
lemma himp_toCommResiduatedLattice (a b : H) :
    @HImp.himp H (toCommResiduatedLattice H).toHImp a b = (a ↠ b) := rfl

/-- The lattice join in a basic hoop is expressible in terms of residuation and meet as
`a ⊔ b = ((a ↠ b) ↠ b) ⊓ ((b ↠ a) ↠ a)`. -/
lemma sup_eq_resid_resid_inf (a b : H) : a ⊔ b = ((a ↠ b) ↠ b) ⊓ ((b ↠ a) ↠ a) := by
  apply le_antisymm
  · refine le_inf ?_ ?_
    · rw [le_resid_iff, sup_mul]
      exact sup_le (mul_resid_le a b) (mul_le_left b (a ↠ b))
    · rw [le_resid_iff, sup_mul]
      exact sup_le (mul_le_left a (b ↠ a)) (mul_resid_le b a)
  · set A := ((a ↠ b) ↠ b) ⊓ ((b ↠ a) ↠ a)
    calc
      A = A * 1 := (mul_one A).symm
      _ = A * ((a ↠ b) ⊔ (b ↠ a)) := by rw [resid_sup_resid a b]
      _ = A * (a ↠ b) ⊔ A * (b ↠ a) := mul_sup A (a ↠ b) (b ↠ a)
      _ ≤ a ⊔ b :=
        sup_le ((mul_le_mul_right inf_le_left (a ↠ b)).trans ((resid_mul_le (a ↠ b) b).trans
          le_sup_right))
          ((mul_le_mul_right inf_le_right (b ↠ a)).trans ((resid_mul_le (b ↠ a) a).trans
            le_sup_left))

/-- Internal syllogism inequality in a basic hoop: `a ↠ b ≤ (b ↠ c) ↠ (a ↠ c)`. -/
lemma resid_le_resid_resid (a b c : H) : a ↠ b ≤ (b ↠ c) ↠ (a ↠ c) := by
  rw [le_resid_iff, le_resid_iff]
  calc
    (a ↠ b) * (b ↠ c) * a = (b ↠ c) * ((a ↠ b) * a) := by
      rw [mul_comm (a ↠ b) (b ↠ c), mul_assoc]
    _ ≤ (b ↠ c) * b := mul_le_mul_left (resid_mul_le a b) (b ↠ c)
    _ ≤ c := resid_mul_le b c
/-- Internal transitivity of residuation in a basic hoop: `(a ↠ b) * (b ↠ c) ≤ a ↠ c`. -/
lemma resid_mul_resid_le (a b c : H) : (a ↠ b) * (b ↠ c) ≤ a ↠ c :=
  (le_resid_iff (b ↠ c) (a ↠ c) (a ↠ b)).mp (resid_le_resid_resid a b c)
/-- Currying and uncurrying identity for residuation: `a ↠ (b ↠ c) = (a * b) ↠ c`. -/
lemma resid_resid_eq_mul_resid (a b c : H) : a ↠ (b ↠ c) = (a * b) ↠ c :=
  le_antisymm (by rw [le_resid_iff, ← mul_assoc, ← le_resid_iff, ← le_resid_iff])
    (by rw [le_resid_iff, le_resid_iff, mul_assoc, ← le_resid_iff])
/-- Exchange of antecedents in nested residuation: `a ↠ (b ↠ c) = b ↠ (a ↠ c)`. -/
lemma resid_comm (a b c : H) : a ↠ (b ↠ c) = b ↠ (a ↠ c) := by
  rw [resid_resid_eq_mul_resid, mul_comm a b, ← resid_resid_eq_mul_resid]
@[simp, grind =] lemma resid_self (a : H) : a ↠ a = 1 := resid_eq_one_iff.mpr le_rfl
@[simp, grind =] lemma one_resid (a : H) : 1 ↠ a = a :=
  le_antisymm (by simpa only [one_mul] using mul_resid_le 1 a) (le_resid a 1)
@[simp, grind =] lemma resid_one (a : H) : a ↠ 1 = 1 := resid_eq_one_iff.mpr (le_one a)
/-- Compatibility of residuation with right multiplication: `a ↠ b ≤ (a * c) ↠ (b * c)`. -/
lemma resid_le_mul_resid_mul (a b c : H) : a ↠ b ≤ (a * c) ↠ (b * c) := by
  rw [le_resid_iff, ← mul_assoc]; exact mul_le_mul_right (resid_mul_le a b) c
/-- Compatibility of residuation with products: `(a ↠ b) * (c ↠ d) ≤ (a * c) ↠ (b * d)`. -/
lemma resid_mul_resid_le_mul_resid_mul (a b c d : H) :
    (a ↠ b) * (c ↠ d) ≤ (a * c) ↠ (b * d) := by
  rw [le_resid_iff]
  have hrearrange : (a ↠ b) * (c ↠ d) * (a * c) = ((a ↠ b) * a) * ((c ↠ d) * c) := by ac_rfl
  rw [hrearrange]; exact mul_le_mul (resid_mul_le a b) (resid_mul_le c d)

/-- Residuation preserves meets in its second argument: `a ↠ (b ⊓ c) = (a ↠ b) ⊓ (a ↠ c)`. -/
lemma resid_inf (a b c : H) : a ↠ (b ⊓ c) = (a ↠ b) ⊓ (a ↠ c) :=
  (galoisConnection_mul_resid a).u_inf

/-- Residuation turns joins in its first argument into meets:
`(a ⊔ b) ↠ c = (a ↠ c) ⊓ (b ↠ c)`. -/
lemma sup_resid (a b c : H) : (a ⊔ b) ↠ c = (a ↠ c) ⊓ (b ↠ c) :=
  le_antisymm (le_inf (resid_le_resid_left le_sup_left c) (resid_le_resid_left le_sup_right c)) <|
    (le_resid_iff _ _ _).mpr <| (mul_sup _ a b).trans_le <|
      sup_le ((le_resid_iff a c _).mp inf_le_left) ((le_resid_iff b c _).mp inf_le_right)

/-- Prelinearity turns meets in the first argument of residuation into joins:
`(a ⊓ b) ↠ c = (a ↠ c) ⊔ (b ↠ c)`. -/
lemma inf_resid (a b c : H) : (a ⊓ b) ↠ c = (a ↠ c) ⊔ (b ↠ c) := by
  apply le_antisymm _ (sup_le (resid_le_resid_left inf_le_left c)
    (resid_le_resid_left inf_le_right c))
  have hstep : ∀ x y : H, ((x ⊓ y) ↠ c) * (x ↠ y) ≤ x ↠ c := fun x y ↦ by
    rw [le_resid_iff, mul_assoc, mul_comm (x ↠ y) x, ← inf_eq_mul_resid]
    exact resid_mul_le (x ⊓ y) c
  calc
    (a ⊓ b) ↠ c = ((a ⊓ b) ↠ c) * ((a ↠ b) ⊔ (b ↠ a)) := by rw [resid_sup_resid, mul_one]
    _ = ((a ⊓ b) ↠ c) * (a ↠ b) ⊔ ((b ⊓ a) ↠ c) * (b ↠ a) := by rw [mul_sup, inf_comm a b]
    _ ≤ (a ↠ c) ⊔ (b ↠ c) := sup_le_sup (hstep a b) (hstep b a)

/-- Prelinearity distributes residuation over joins in its second argument:
`a ↠ (b ⊔ c) = (a ↠ b) ⊔ (a ↠ c)`. -/
lemma resid_sup (a b c : H) : a ↠ (b ⊔ c) = (a ↠ b) ⊔ (a ↠ c) := by
  apply le_antisymm _ (sup_le (resid_le_resid_right le_sup_left a)
    (resid_le_resid_right le_sup_right a))
  have hstep : ∀ x y : H, (a ↠ (x ⊔ y)) * (x ↠ y) ≤ a ↠ y := fun x y ↦ by
    rw [le_resid_iff]
    calc
      (a ↠ (x ⊔ y)) * (x ↠ y) * a = (x ↠ y) * ((a ↠ (x ⊔ y)) * a) := by ac_rfl
      _ ≤ (x ↠ y) * (x ⊔ y) := mul_le_mul_left (resid_mul_le a (x ⊔ y)) (x ↠ y)
      _ = (x ↠ y) * x ⊔ (x ↠ y) * y := mul_sup (x ↠ y) x y
      _ ≤ y := sup_le (resid_mul_le x y) (mul_le_right (x ↠ y) y)
  calc
    a ↠ (b ⊔ c) = (a ↠ (b ⊔ c)) * ((b ↠ c) ⊔ (c ↠ b)) := by rw [resid_sup_resid, mul_one]
    _ = (a ↠ (b ⊔ c)) * (b ↠ c) ⊔ (a ↠ (c ⊔ b)) * (c ↠ b) := by rw [mul_sup, sup_comm b c]
    _ ≤ (a ↠ c) ⊔ (a ↠ b) := sup_le_sup (hstep b c) (hstep c b)
    _ = (a ↠ b) ⊔ (a ↠ c) := sup_comm (a ↠ c) (a ↠ b)

/-- Every basic hoop satisfies the equational basic-hoop prelinearity identity
`((a ↠ b) ↠ c) ↠ (((b ↠ a) ↠ c) ↠ c) = 1`. -/
theorem basic_ax (a b c : H) : ((a ↠ b) ↠ c) ↠ (((b ↠ a) ↠ c) ↠ c) = 1 := by
  rw [resid_eq_one_iff, le_resid_iff]
  refine (mul_le_inf _ _).trans_eq ?_
  rw [← sup_resid, resid_sup_resid, one_resid]

end Identities

section EquationalAndBLBridges

/-- Construct a `BasicHoop` structure on a commutative monoid `H` from a binary residuation
operation `resid` satisfying the pure hoop identities (`resid_self`, `mul_resid_comm`,
`resid_mul`, `resid_one`) together with the equational basic prelinearity axiom `basic_ax`. -/
@[expose, instance_reducible]
def ofHoopAxioms {H : Type*} [CommMonoid H] (resid : H → H → H)
    (resid_self : ∀ x : H, resid x x = 1)
    (mul_resid_comm : ∀ x y : H, x * resid x y = y * resid y x)
    (resid_mul : ∀ x y z : H, resid (x * y) z = resid x (resid y z))
    (resid_one : ∀ x : H, resid x 1 = 1)
    (basic_ax : ∀ x y z : H, resid (resid (resid x y) z) (resid (resid (resid y x) z) z) = 1) :
    BasicHoop H :=
  let one_resid : ∀ x : H, resid 1 x = x := fun x ↦ by
    calc
      resid 1 x = 1 * resid 1 x := (one_mul _).symm
      _ = x * resid x 1 := mul_resid_comm 1 x
      _ = x * 1 := by rw [resid_one]
      _ = x := mul_one x
  let resid_comm : ∀ x y z : H, resid x (resid y z) = resid y (resid x z) := fun x y z ↦ by
    rw [← resid_mul, mul_comm, resid_mul]
  let mul_resid_le : ∀ x y : H, resid (x * resid x y) y = 1 := fun x y ↦ by
    rw [mul_resid_comm x y, resid_mul, resid_comm, resid_self, resid_one]
  let mul_le_left : ∀ x y : H, resid (x * y) x = 1 := fun x y ↦ by
    rw [mul_comm, resid_mul, resid_self, resid_one]
  let eq_mul_resid_of_le : ∀ {x y : H}, resid x y = 1 → x = y * resid y x := fun {x y} hxy ↦ by
    calc
      x = x * 1 := (mul_one x).symm
      _ = x * resid x y := by rw [hxy]
      _ = y * resid y x := mul_resid_comm x y
  let le_trans' : ∀ a b c : H, resid a b = 1 → resid b c = 1 → resid a c = 1 :=
    fun a b c hab hbc ↦ by
      rw [eq_mul_resid_of_le hab, mul_comm, resid_mul, hbc, resid_one]
  let infOp : H → H → H := fun x y ↦ x * resid x y
  let le_inf' : ∀ a b c : H, resid a b = 1 → resid a c = 1 → resid a (infOp b c) = 1 :=
    fun a b c hab hac ↦ by
      have ha : a = b * resid b a := eq_mul_resid_of_le hab
      have hbc : resid (resid b a) (resid b c) = 1 := by
        rw [← resid_mul, mul_comm, ← ha]; exact hac
      have hsub : resid b a = resid b c * resid (resid b c) (resid b a) := eq_mul_resid_of_le hbc
      have hprod : a = infOp b c * resid (resid b c) (resid b a) := by
        dsimp only [infOp]
        calc
          a = b * (resid b c * resid (resid b c) (resid b a)) := by rw [← hsub, ← ha]
          _ = b * resid b c * resid (resid b c) (resid b a) := (mul_assoc _ _ _).symm
      rw [hprod]
      exact mul_le_left (infOp b c) _
  let supOp : H → H → H := fun x y ↦ infOp (resid (resid x y) y) (resid (resid y x) x)
  let lat : Lattice H :=
    { le x y := resid x y = 1
      lt x y := resid x y = 1 ∧ ¬ resid y x = 1
      le_refl := resid_self
      le_trans := le_trans'
      lt_iff_le_not_ge _ _ := Iff.rfl
      le_antisymm x y hxy hyx := by rw [eq_mul_resid_of_le hxy, hyx, mul_one]
      inf := infOp
      inf_le_left x y := mul_le_left x (resid x y)
      inf_le_right := mul_resid_le
      le_inf := le_inf'
      sup := supOp
      le_sup_left x y :=
        le_inf' x _ _ (by rw [← resid_mul]; exact mul_resid_le x y)
          (by rw [resid_comm, resid_self, resid_one])
      le_sup_right x y :=
        le_inf' y _ _ (by rw [resid_comm, resid_self, resid_one])
          (by rw [← resid_mul]; exact mul_resid_le y x)
      sup_le x y c hxc hyc := by
        set s := supOp x y
        have hs₁ : resid s (resid (resid x y) y) = 1 := mul_le_left _ _
        have hs₂ : resid s (resid (resid y x) x) = 1 := mul_resid_le _ _
        have hxy_sc : resid (resid x y) (resid s c) = 1 := by
          rw [← resid_mul, mul_comm]
          exact le_trans' (s * resid x y) y c (by rwa [resid_mul]) hyc
        have hyx_sc : resid (resid y x) (resid s c) = 1 := by
          rw [← resid_mul, mul_comm]
          exact le_trans' (s * resid y x) x c (by rwa [resid_mul]) hxc
        have hax := basic_ax x y (resid s c)
        rwa [hxy_sc, hyx_sc, one_resid, one_resid] at hax }
  { toLattice := lat
    toOrderTop := @OrderTop.mk H lat.toPartialOrder.toLE ⟨1⟩ resid_one
    toCommMonoid := inferInstance
    one_eq_top := rfl
    resid := resid
    le_resid_iff a b c := iff_of_eq (congrArg (· = 1) (resid_mul c a b).symm)
    inf_eq_mul_resid _ _ := rfl
    resid_sup_resid a b := by
      have hpre : ∀ x y : H, resid (resid (resid x y) (resid y x)) (resid y x) = 1 := fun x y ↦ by
        have h := basic_ax y x (resid y x)
        rwa [resid_self, one_resid] at h
      change infOp (resid (resid (resid a b) (resid b a)) (resid b a))
        (resid (resid (resid b a) (resid a b)) (resid a b)) = 1
      dsimp only [infOp]
      rw [hpre a b, hpre b a, resid_self, mul_one] }

@[simp]
lemma resid_ofHoopAxioms {H : Type*} [CommMonoid H] (resid : H → H → H)
    (h₁ : ∀ x : H, resid x x = 1) (h₂ : ∀ x y : H, x * resid x y = y * resid y x)
    (h₃ : ∀ x y z : H, resid (x * y) z = resid x (resid y z)) (h₄ : ∀ x : H, resid x 1 = 1)
    (h₅ : ∀ x y z : H, resid (resid (resid x y) z) (resid (resid (resid y x) z) z) = 1) (a b : H) :
    @BasicHoop.resid H (ofHoopAxioms resid h₁ h₂ h₃ h₄ h₅) a b = resid a b := rfl

@[simp]
lemma le_ofHoopAxioms_iff {H : Type*} [CommMonoid H] (resid : H → H → H)
    (h₁ : ∀ x : H, resid x x = 1) (h₂ : ∀ x y : H, x * resid x y = y * resid y x)
    (h₃ : ∀ x y z : H, resid (x * y) z = resid x (resid y z)) (h₄ : ∀ x : H, resid x 1 = 1)
    (h₅ : ∀ x y z : H, resid (resid (resid x y) z) (resid (resid (resid y x) z) z) = 1) {a b : H} :
    @LE.le H (ofHoopAxioms resid h₁ h₂ h₃ h₄ h₅).toLattice.toPartialOrder.toLE a b ↔
      resid a b = 1 := Iff.rfl

/-- Rebuilding a `BasicHoop` from its own multiplication and residuation via `ofHoopAxioms`
recovers the original `BasicHoop` structure. -/
theorem ofHoopAxioms_resid (H : Type*) [BasicHoop H] :
    ofHoopAxioms (H := H) BasicHoop.resid resid_self mul_resid_comm
      (fun x y z ↦ (resid_resid_eq_mul_resid x y z).symm) resid_one basic_ax = ‹BasicHoop H› :=
  BasicHoop.ext (fun _ _ ↦ le_iff_resid_eq_one.symm) (fun _ _ ↦ rfl)

/-- Any basic hoop `H` possessing a least element `b` (`∀ x : H, b ≤ x`) extends to a `BLAlgebra`
with `0 = ⊥ = b`, sharing its `Lattice`, `OrderTop`, `CommMonoid`, and `resid` operations
definitionally. -/
@[expose, instance_reducible]
def toBLAlgebraOfLeast {H : Type*} [BasicHoop H] (b : H) (hb : ∀ x : H, b ≤ x) :
    BLAlgebra H where
  bot := b
  bot_le := hb
  zero := b
  zero_eq_bot := rfl
  one_eq_top := BasicHoop.one_eq_top
  resid := BasicHoop.resid
  le_resid_iff := BasicHoop.le_resid_iff
  inf_eq_mul_resid := BasicHoop.inf_eq_mul_resid
  resid_sup_resid := BasicHoop.resid_sup_resid

@[simp]
lemma zero_toBLAlgebraOfLeast {H : Type*} [BasicHoop H] (b : H) (hb : ∀ x : H, b ≤ x) :
    @Zero.zero H (toBLAlgebraOfLeast b hb).toZero = b := rfl

@[simp]
lemma bot_toBLAlgebraOfLeast {H : Type*} [BasicHoop H] (b : H) (hb : ∀ x : H, b ≤ x) :
    @Bot.bot H (toBLAlgebraOfLeast b hb).toBot = b := rfl

@[simp]
lemma resid_toBLAlgebraOfLeast {H : Type*} [BasicHoop H] (b : H) (hb : ∀ x : H, b ≤ x) (x y : H) :
    @BLAlgebra.resid H (toBLAlgebraOfLeast b hb) x y = (x ↠ y) := rfl

end EquationalAndBLBridges

end BasicHoop

namespace BLAlgebra

/-- Every BL-algebra carries an underlying `BasicHoop` structure obtained by forgetting `0` and
`⊥`, sharing its `Lattice`, `OrderTop`, `CommMonoid`, and `resid` operations definitionally.
Declared as an `@[expose, instance_reducible] def` rather than a global `instance` so that
`BLAlgebra` carriers incur zero typeclass diamonds. -/
@[expose, instance_reducible]
def toBasicHoop (L : Type*) [BLAlgebra L] : BasicHoop L where
  one_eq_top := BLAlgebra.one_eq_top
  resid := BLAlgebra.resid
  le_resid_iff := BLAlgebra.le_resid_iff
  inf_eq_mul_resid := BLAlgebra.inf_eq_mul_resid
  resid_sup_resid := BLAlgebra.resid_sup_resid

@[simp, grind =]
lemma resid_toBasicHoop {L : Type*} [BLAlgebra L] (a b : L) :
    @BasicHoop.resid L (BLAlgebra.toBasicHoop L) a b = BLAlgebra.resid a b := rfl

@[simp]
lemma toBasicHoop_toBLAlgebraOfLeast {H : Type*} [BasicHoop H] (b : H) (hb : ∀ x : H, b ≤ x) :
    @BLAlgebra.toBasicHoop H (BasicHoop.toBLAlgebraOfLeast b hb) = ‹BasicHoop H› := rfl

end BLAlgebra

end CoreBasicHoop

section BaseAndProductInstances

open BasicHoop

namespace PUnit

/-- Canonical one-element basic hoop structure on `PUnit`. -/
instance instBasicHoop : BasicHoop _root_.PUnit where
  one_eq_top := rfl
  resid _ _ := _root_.PUnit.unit
  le_resid_iff _ _ _ := by simp
  inf_eq_mul_resid _ _ := rfl
  resid_sup_resid _ _ := rfl

end PUnit

namespace Prod

/-- Componentwise basic hoop structure on binary Cartesian products `H × K`. -/
instance instBasicHoop {H K : Type*} [BasicHoop H] [BasicHoop K] : BasicHoop (H × K) where
  one_eq_top := _root_.Prod.ext one_eq_top one_eq_top
  resid x y := (x.1 ↠ y.1, x.2 ↠ y.2)
  le_resid_iff x y z := and_congr (le_resid_iff x.1 y.1 z.1) (le_resid_iff x.2 y.2 z.2)
  inf_eq_mul_resid x y := _root_.Prod.ext (inf_eq_mul_resid x.1 y.1) (inf_eq_mul_resid x.2 y.2)
  resid_sup_resid x y := _root_.Prod.ext (resid_sup_resid x.1 y.1) (resid_sup_resid x.2 y.2)

variable {H K : Type*} [BasicHoop H] [BasicHoop K]

@[simp, grind =] lemma fst_hoopResid (x y : H × K) : (x ↠ y).1 = (x.1 ↠ y.1) := rfl
@[simp, grind =] lemma snd_hoopResid (x y : H × K) : (x ↠ y).2 = (x.2 ↠ y.2) := rfl
@[simp, grind =]
lemma mk_hoopResid_mk (a₁ a₂ : H) (b₁ b₂ : K) : ((a₁, b₁) ↠ (a₂, b₂)) = (a₁ ↠ a₂, b₁ ↠ b₂) := rfl

end Prod

namespace Pi

/-- Pointwise basic hoop structure on indexed direct products `∀ i, H i`. -/
instance instBasicHoop {ι : Type*} {H : ι → Type*} [∀ i, BasicHoop (H i)] :
    BasicHoop (∀ i, H i) where
  one_eq_top := funext fun _ ↦ one_eq_top
  resid f g i := f i ↠ g i
  le_resid_iff f g h := forall_congr' fun i ↦ le_resid_iff (f i) (g i) (h i)
  inf_eq_mul_resid f g := funext fun i ↦ inf_eq_mul_resid (f i) (g i)
  resid_sup_resid f g := funext fun i ↦ resid_sup_resid (f i) (g i)

@[simp, grind =]
lemma pi_hoopResid_apply {ι : Type*} {H : ι → Type*} [∀ i, BasicHoop (H i)]
    (f g : ∀ i, H i) (i : ι) : (f ↠ g) i = (f i ↠ g i) := rfl

end Pi

namespace ULift

/-- Canonical basic hoop structure on the universe lift `ULift H` of any `BasicHoop`. -/
instance instBasicHoop.{w, u} {H : Type u} [BasicHoop H] : BasicHoop (_root_.ULift.{w, u} H) where
  one_eq_top := _root_.ULift.ext one_eq_top
  resid a b := _root_.ULift.up (a.down ↠ b.down)
  le_resid_iff a b c := le_resid_iff a.down b.down c.down
  inf_eq_mul_resid a b := _root_.ULift.ext (inf_eq_mul_resid a.down b.down)
  resid_sup_resid a b := _root_.ULift.ext (resid_sup_resid a.down b.down)

universe w u
variable {H : Type u} [BasicHoop H]

@[simp, grind =]
lemma down_hoopResid (a b : _root_.ULift.{w, u} H) : (a ↠ b).down = (a.down ↠ b.down) := rfl

@[simp, grind =]
lemma up_hoopResid (a b : H) :
    _root_.ULift.up.{w} (a ↠ b) = (_root_.ULift.up.{w} a ↠ _root_.ULift.up.{w} b) := rfl

end ULift

namespace ResiduatedLattice.NonposIntRL

open _root_.ResiduatedLattice (NonposIntRL)
open _root_.ResiduatedLattice.NonposIntRL

/-- Canonical `BasicHoop` structure on the non-positive integers `NonposIntRL` (`ℤ⁻`), sharing its
`Lattice` and `Monoid` structures definitionally with `NonposIntRL.instResiduatedLattice`, with
greatest element `1 = ⟨0, _⟩` and residuation `x ↠ y = ldiv x y = min (-x + y, 0)`. -/
instance toBasicHoop : BasicHoop NonposIntRL where
  toLattice := instResiduatedLattice.toLattice
  toOrderTop :=
    { top := 1
      le_top x := x.2 }
  toCommMonoid :=
    { toMonoid := instResiduatedLattice.toMonoid
      mul_comm := isComm }
  one_eq_top := rfl
  resid := ldiv
  le_resid_iff a b c := by rw [← _root_.ResiduatedLattice.mul_le_iff_le_ldiv, isComm a c]
  inf_eq_mul_resid a b := by
    apply Subtype.ext
    simp only [val_inf, val_mul, val_ldiv]
    have : a.1 ≤ 0 := a.2
    have : b.1 ≤ 0 := b.2
    omega
  resid_sup_resid a b := by
    apply Subtype.ext
    simp only [val_sup, val_ldiv, val_one]
    omega

@[simp, grind =] lemma resid_eq_ldiv (x y : NonposIntRL) : (x ↠ y) = ldiv x y := rfl
@[simp, grind =] lemma val_top : (⊤ : NonposIntRL).1 = 0 := rfl

/-- `NonposIntRL` has no least element (`b - 1 < b` for every non-positive integer `b`), witnessing
a nontrivial `BasicHoop` whose carrier has no bottom element. -/
theorem not_exists_least : ¬ ∃ b : NonposIntRL, ∀ x : NonposIntRL, b ≤ x := by
  rintro ⟨b, hb⟩
  have hb0 : b.1 ≤ 0 := b.2
  have hstep : b ≤ ⟨b.1 - 1, by omega⟩ := hb ⟨b.1 - 1, by omega⟩
  change b.1 ≤ b.1 - 1 at hstep
  omega

end ResiduatedLattice.NonposIntRL

end BaseAndProductInstances

section MorphismsAndSubhoops

namespace BasicHoop

/-- Bundled homomorphism `f : H → K` between basic hoops preserving `1`, `*`, and `↠`. -/
structure Hom (H K : Type*) [BasicHoop H] [BasicHoop K] where
  /-- Underlying function of a hoop homomorphism. -/
  toFun : H → K
  /-- Preservation of the unit element: `f 1 = 1`. -/
  map_one' : toFun 1 = 1
  /-- Preservation of monoid multiplication: `f (a * b) = f a * f b`. -/
  map_mul' : ∀ a b : H, toFun (a * b) = toFun a * toFun b
  /-- Preservation of residuation: `f (a ↠ b) = (f a ↠ f b)`. -/
  map_resid' : ∀ a b : H, toFun (a ↠ b) = (toFun a ↠ toFun b)

namespace Hom

/-- Function coercion for bundled hoop homomorphisms `BasicHoop.Hom`. -/
instance instFunLike {H K : Type*} [BasicHoop H] [BasicHoop K] : FunLike (Hom H K) H K where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

section BasicAndProd

variable {H K M : Type*} [BasicHoop H] [BasicHoop K] [BasicHoop M]

@[ext] lemma ext {f g : Hom H K} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h
@[simp, grind =] lemma toFun_eq_coe (f : Hom H K) : f.toFun = ⇑f := rfl

@[simp, grind =]
lemma mk_apply (f : H → K) (h1 : f 1 = 1) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hresid : ∀ a b, f (a ↠ b) = (f a ↠ f b)) (a : H) :
    (mk f h1 hmul hresid) a = f a := rfl

@[simp, grind =] lemma map_one (f : Hom H K) : f 1 = 1 := f.map_one'
@[simp, grind =] lemma map_mul (f : Hom H K) (a b : H) : f (a * b) = f a * f b := f.map_mul' a b
@[simp, grind =]
lemma map_resid (f : Hom H K) (a b : H) : f (a ↠ b) = (f a ↠ f b) := f.map_resid' a b

@[simp, grind =]
theorem map_top (f : Hom H K) : f ⊤ = ⊤ := by rw [← one_eq_top, f.map_one, one_eq_top]

/-- Every hoop homomorphism preserves lattice meet `⊓`. -/
@[simp, grind =]
theorem map_inf (f : Hom H K) (a b : H) : f (a ⊓ b) = f a ⊓ f b := by
  rw [inf_eq_mul_resid, f.map_mul, f.map_resid, ← inf_eq_mul_resid]

/-- Every hoop homomorphism preserves lattice join `⊔`. -/
@[simp, grind =]
theorem map_sup (f : Hom H K) (a b : H) : f (a ⊔ b) = f a ⊔ f b := by
  rw [sup_eq_resid_resid_inf, f.map_inf, f.map_resid, f.map_resid, f.map_resid, f.map_resid,
    ← sup_eq_resid_resid_inf]

/-- Every hoop homomorphism is monotone with respect to the lattice order. -/
theorem monotone (f : Hom H K) : Monotone f := fun a b hab ↦ by
  rw [le_iff_resid_eq_one, ← f.map_resid, le_iff_resid_eq_one.mp hab, f.map_one]

/-- Construct a `BasicHoop.Hom` from a map preserving `*` and `↠`
(`f 1 = 1` follows from `1 = 1 ↠ 1`). -/
@[expose]
def ofMapMulResid (f : H → K) (hmul : ∀ a b : H, f (a * b) = f a * f b)
    (hresid : ∀ a b : H, f (a ↠ b) = (f a ↠ f b)) : Hom H K where
  toFun := f
  map_one' := by have h1 : (1 : H) = (1 ↠ 1) := (resid_self 1).symm; rw [h1, hresid, resid_self]
  map_mul' := hmul
  map_resid' := hresid

@[simp, grind =]
lemma ofMapMulResid_apply (f : H → K) (hmul : ∀ a b : H, f (a * b) = f a * f b)
    (hresid : ∀ a b : H, f (a ↠ b) = (f a ↠ f b)) (a : H) :
    ofMapMulResid f hmul hresid a = f a := rfl

variable (H) in
/-- Identity hoop homomorphism on `H`. -/
@[expose]
def id : Hom H H := ⟨fun a ↦ a, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
lemma id_def : Hom.id H = ⟨_root_.id, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl
@[simp, grind =] lemma id_apply (a : H) : Hom.id H a = a := rfl

/-- Composition of hoop homomorphisms `g.comp f`. -/
@[expose]
def comp (g : Hom K M) (f : Hom H K) : Hom H M :=
  ⟨fun a ↦ g (f a), by rw [f.map_one, g.map_one], fun a b ↦ by rw [f.map_mul, g.map_mul],
    fun a b ↦ by rw [f.map_resid, g.map_resid]⟩
lemma comp_def (g : Hom K M) (f : Hom H K) :
    g.comp f = ⟨g ∘ f, by simp, fun a b ↦ by simp, fun a b ↦ by simp⟩ := rfl
@[simp, grind =] lemma comp_apply (g : Hom K M) (f : Hom H K) (a : H) :
    g.comp f a = g (f a) := rfl
@[simp, grind =] lemma id_comp (f : Hom H K) : (Hom.id K).comp f = f := by ext; rfl
@[simp, grind =] lemma comp_id (f : Hom H K) : f.comp (Hom.id H) = f := by ext; rfl
/-- Associativity of hoop homomorphism composition. -/
lemma comp_assoc {P : Type*} [BasicHoop P] (h : Hom M P) (g : Hom K M) (f : Hom H K) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

variable (H K) in
/-- First projection `H × K → H` as a bundled hoop homomorphism. -/
@[expose]
def fst : Hom (H × K) H := ⟨Prod.fst, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
lemma fst_def : Hom.fst H K = ⟨Prod.fst, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl
@[simp, grind =] lemma fst_apply (x : H × K) : Hom.fst H K x = x.1 := rfl

variable (H K) in
/-- Second projection `H × K → K` as a bundled hoop homomorphism. -/
@[expose]
def snd : Hom (H × K) K := ⟨Prod.snd, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
lemma snd_def : Hom.snd H K = ⟨Prod.snd, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl
@[simp, grind =] lemma snd_apply (x : H × K) : Hom.snd H K x = x.2 := rfl

/-- Universal pairing homomorphism `M → H × K` of two hoop homomorphisms. -/
@[expose]
def prod (f : Hom M H) (g : Hom M K) : Hom M (H × K) :=
  ⟨fun a ↦ (f a, g a), Prod.ext f.map_one g.map_one,
    fun a b ↦ Prod.ext (f.map_mul a b) (g.map_mul a b),
    fun a b ↦ Prod.ext (f.map_resid a b) (g.map_resid a b)⟩
lemma prod_def (f : Hom M H) (g : Hom M K) :
    f.prod g = ⟨fun a ↦ (f a, g a), Prod.ext f.map_one g.map_one,
      fun a b ↦ Prod.ext (f.map_mul a b) (g.map_mul a b),
      fun a b ↦ Prod.ext (f.map_resid a b) (g.map_resid a b)⟩ := rfl
@[simp, grind =] lemma prod_apply (f : Hom M H) (g : Hom M K) (a : M) :
    f.prod g a = (f a, g a) := rfl
@[simp, grind =] lemma fst_comp_prod (f : Hom M H) (g : Hom M K) :
    (Hom.fst H K).comp (f.prod g) = f := by ext; rfl
@[simp, grind =] lemma snd_comp_prod (f : Hom M H) (g : Hom M K) :
    (Hom.snd H K).comp (f.prod g) = g := by ext; rfl

end BasicAndProd

/-- Coordinate projection `(∀ j, H j) → H i` of an indexed direct product of basic hoops. -/
@[expose]
def proj {ι : Type*} (H : ι → Type*) [∀ j, BasicHoop (H j)] (i : ι) :
    Hom (∀ j, H j) (H i) := ⟨fun f ↦ f i, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
lemma proj_def {ι : Type*} (H : ι → Type*) [∀ j, BasicHoop (H j)] (i : ι) :
    Hom.proj H i = ⟨fun f ↦ f i, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl
@[simp, grind =]
lemma proj_apply {ι : Type*} {H : ι → Type*} [∀ j, BasicHoop (H j)] (i : ι) (f : ∀ j, H j) :
    Hom.proj H i f = f i := rfl

/-- Universal indexed pairing homomorphism `M → ∀ i, H i` induced by
`f : ∀ i, BasicHoop.Hom M (H i)`. -/
@[expose]
def pi {ι : Type*} {H : ι → Type*} [∀ j, BasicHoop (H j)] {M : Type*} [BasicHoop M]
    (f : ∀ i, Hom M (H i)) : Hom M (∀ i, H i) :=
  ⟨fun a i ↦ f i a, funext fun i ↦ (f i).map_one,
    fun a b ↦ funext fun i ↦ (f i).map_mul a b, fun a b ↦ funext fun i ↦ (f i).map_resid a b⟩
lemma pi_def {ι : Type*} {H : ι → Type*} [∀ j, BasicHoop (H j)] {M : Type*} [BasicHoop M]
    (f : ∀ i, Hom M (H i)) :
    Hom.pi f = ⟨fun a i ↦ f i a, funext fun i ↦ (f i).map_one,
      fun a b ↦ funext fun i ↦ (f i).map_mul a b,
      fun a b ↦ funext fun i ↦ (f i).map_resid a b⟩ := rfl
@[simp, grind =]
lemma pi_apply {ι : Type*} {H : ι → Type*} [∀ j, BasicHoop (H j)] {M : Type*} [BasicHoop M]
    (f : ∀ i, Hom M (H i)) (a : M) (i : ι) : Hom.pi f a i = f i a := rfl
@[simp, grind =]
lemma proj_comp_pi {ι : Type*} {H : ι → Type*} [∀ j, BasicHoop (H j)] {M : Type*} [BasicHoop M]
    (f : ∀ i, Hom M (H i)) (i : ι) : (Hom.proj H i).comp (Hom.pi f) = f i := by
  ext; rfl

end Hom

/-- Bundled isomorphism `e : H ≃ K` between basic hoops preserving `1`, `*`, and `↠`. -/
structure Equiv (H K : Type*) [BasicHoop H] [BasicHoop K] extends H ≃ K, Hom H K

/-- Underlying equivalence of a `BasicHoop.Equiv`. -/
add_decl_doc Equiv.toEquiv
/-- Underlying `BasicHoop.Hom` of a `BasicHoop.Equiv`. -/
add_decl_doc Equiv.toHom

namespace Equiv

/-- Equivalence-like coercion for bundled hoop isomorphisms `BasicHoop.Equiv`. -/
instance instEquivLike {H K : Type*} [BasicHoop H] [BasicHoop K] :
    EquivLike (Equiv H K) H K where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' | ⟨⟨_, _, _, _⟩, _, _, _⟩, ⟨⟨_, _, _, _⟩, _, _, _⟩, rfl, rfl => rfl

variable {H K M : Type*} [BasicHoop H] [BasicHoop K] [BasicHoop M]

@[ext] lemma ext {e₁ e₂ : Equiv H K} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp, grind =] lemma coe_toEquiv (e : Equiv H K) : ⇑e.toEquiv = ⇑e := rfl
@[simp, grind =] lemma coe_toHom (e : Equiv H K) : ⇑e.toHom = ⇑e := rfl
lemma toHom_eq_coe (e : Equiv H K) :
    e.toHom = ⟨⇑e, e.map_one', e.map_mul', e.map_resid'⟩ := rfl
@[simp, grind =] lemma map_one (e : Equiv H K) : e 1 = 1 := e.toHom.map_one
@[simp, grind =] lemma map_top (e : Equiv H K) : e ⊤ = ⊤ := e.toHom.map_top
@[simp, grind =] lemma map_mul (e : Equiv H K) (a b : H) : e (a * b) = e a * e b :=
  e.toHom.map_mul a b
@[simp, grind =] lemma map_resid (e : Equiv H K) (a b : H) : e (a ↠ b) = (e a ↠ e b) :=
  e.toHom.map_resid a b
@[simp, grind =] lemma map_inf (e : Equiv H K) (a b : H) : e (a ⊓ b) = e a ⊓ e b :=
  e.toHom.map_inf a b
@[simp, grind =] lemma map_sup (e : Equiv H K) (a b : H) : e (a ⊔ b) = e a ⊔ e b :=
  e.toHom.map_sup a b

/-- Every hoop isomorphism reflects and preserves the lattice order. -/
@[simp, grind =]
theorem map_le_map_iff (e : Equiv H K) {a b : H} : e a ≤ e b ↔ a ≤ b := by
  rw [le_iff_resid_eq_one, le_iff_resid_eq_one, ← e.map_resid, ← e.map_one]
  exact (EquivLike.injective e).eq_iff

/-- Underlying order isomorphism `H ≃o K` of a `BasicHoop.Equiv`. -/
@[expose]
def toOrderIso (e : Equiv H K) : H ≃o K := ⟨e.toEquiv, e.map_le_map_iff⟩
lemma toOrderIso_def (e : Equiv H K) : e.toOrderIso = ⟨e.toEquiv, e.map_le_map_iff⟩ := rfl
@[simp, grind =] lemma toOrderIso_apply (e : Equiv H K) (a : H) : e.toOrderIso a = e a := rfl

variable (H) in
/-- Identity hoop isomorphism on `H`. -/
@[expose]
def refl : Equiv H H := ⟨_root_.Equiv.refl H, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
lemma refl_def : Equiv.refl H = ⟨_root_.Equiv.refl H, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl
@[simp, grind =] lemma refl_apply (a : H) : Equiv.refl H a = a := rfl

/-- Inverse of a hoop isomorphism `e : BasicHoop.Equiv H K`. -/
@[expose]
def symm (e : Equiv H K) : Equiv K H where
  toEquiv := e.toEquiv.symm
  map_one' := (EquivLike.injective e) ((e.right_inv 1).trans e.map_one.symm)
  map_mul' a b := (EquivLike.injective e) <| by
    change e (e.toEquiv.symm (a * b)) = e (e.toEquiv.symm a * e.toEquiv.symm b)
    rw [e.map_mul]
    exact (e.right_inv (a * b)).trans (congrArg₂ (· * ·) (e.right_inv a) (e.right_inv b)).symm
  map_resid' a b := (EquivLike.injective e) <| by
    change e (e.toEquiv.symm (a ↠ b)) = e (e.toEquiv.symm a ↠ e.toEquiv.symm b)
    rw [e.map_resid]
    exact (e.right_inv (a ↠ b)).trans (congrArg₂ (· ↠ ·) (e.right_inv a) (e.right_inv b)).symm

@[simp, grind =] lemma symm_symm (e : Equiv H K) : e.symm.symm = e := by ext; rfl
@[simp, grind =] lemma symm_apply_apply (e : Equiv H K) (a : H) : e.symm (e a) = a :=
  e.left_inv a
@[simp, grind =] lemma apply_symm_apply (e : Equiv H K) (b : K) : e (e.symm b) = b :=
  e.right_inv b
@[simp, grind =] lemma toOrderIso_symm_apply (e : Equiv H K) (b : K) :
    e.toOrderIso.symm b = e.symm b := rfl

/-- Composition of hoop isomorphisms `e₁.trans e₂`. -/
@[expose]
def trans (e₁ : Equiv H K) (e₂ : Equiv K M) : Equiv H M where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  __ := e₂.toHom.comp e₁.toHom
@[simp, grind =] lemma trans_apply (e₁ : Equiv H K) (e₂ : Equiv K M) (a : H) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl
@[simp, grind =] lemma toHom_refl : (Equiv.refl H).toHom = Hom.id H := rfl
@[simp, grind =] lemma toHom_trans (e₁ : Equiv H K) (e₂ : Equiv K M) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := rfl
@[simp, grind =] lemma symm_comp_toHom (e : Equiv H K) :
    e.symm.toHom.comp e.toHom = Hom.id H := by ext a; exact e.symm_apply_apply a
@[simp, grind =] lemma toHom_comp_symm (e : Equiv H K) :
    e.toHom.comp e.symm.toHom = Hom.id K := by ext b; exact e.apply_symm_apply b

end Equiv

end BasicHoop

open BasicHoop

/-- Canonical hoop isomorphism `H ≃ ULift H` lifting a `BasicHoop` across universes. -/
@[expose]
def ULift.hoopEquiv.{w, u} (H : Type u) [BasicHoop H] : BasicHoop.Equiv H (ULift.{w, u} H) :=
  ⟨_root_.Equiv.ulift.symm, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
@[simp, grind =] lemma ULift.hoopEquiv_apply.{w, u} {H : Type u} [BasicHoop H] (a : H) :
    ULift.hoopEquiv.{w, u} H a = ULift.up a := rfl
@[simp, grind =]
lemma ULift.hoopEquiv_symm_apply.{w, u} {H : Type u} [BasicHoop H] (a : ULift.{w, u} H) :
    (ULift.hoopEquiv.{w, u} H).symm a = a.down := rfl

/-- A subhoop of a basic hoop `H` is a subset containing `1` and closed under monoid multiplication
`*` and residuation `↠` (and hence automatically closed under `⊓` and `⊔`). -/
structure Subhoop (H : Type*) [BasicHoop H] where
  /-- Underlying subset of elements of the subhoop. -/
  carrier : Set H
  /-- The monoid unit `1` belongs to the subhoop. -/
  one_mem' : (1 : H) ∈ carrier
  /-- Multiplicative closure: if `a, b ∈ carrier`, then `a * b ∈ carrier`. -/
  mul_mem' : ∀ {a b : H}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Residual closure: if `a, b ∈ carrier`, then `(a ↠ b) ∈ carrier`. -/
  resid_mem' : ∀ {a b : H}, a ∈ carrier → b ∈ carrier → (a ↠ b) ∈ carrier

namespace Subhoop

variable {H : Type*} [BasicHoop H]

/-- `SetLike` coercion identifying a subhoop `S : Subhoop H` with its underlying set. -/
instance instSetLike : SetLike (Subhoop H) H where
  coe S := S.carrier
  coe_injective | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

/-- Subhoops are partially ordered by set inclusion `S ≤ T ↔ (S : Set H) ⊆ T`. -/
instance instPartialOrder : PartialOrder (Subhoop H) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

@[ext] theorem ext {S T : Subhoop H} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := SetLike.ext h
@[simp, grind =] lemma mem_carrier {S : Subhoop H} {x : H} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl
@[simp, grind =] lemma mem_mk {s : Set H} {h₁ h₂ h₃} {x : H} :
    x ∈ (⟨s, h₁, h₂, h₃⟩ : Subhoop H) ↔ x ∈ s := Iff.rfl

@[simp] lemma one_mem (S : Subhoop H) : (1 : H) ∈ S := S.one_mem'
@[simp] lemma top_mem (S : Subhoop H) : (⊤ : H) ∈ S := one_eq_top (H := H) ▸ S.one_mem
/-- Closure of a subhoop under monoid multiplication `*`. -/
lemma mul_mem (S : Subhoop H) {a b : H} (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S := S.mul_mem' ha hb
/-- Closure of a subhoop under residuation `↠`. -/
lemma resid_mem (S : Subhoop H) {a b : H} (ha : a ∈ S) (hb : b ∈ S) : (a ↠ b) ∈ S :=
  S.resid_mem' ha hb
/-- Automatic closure of any subhoop under lattice meet `⊓` via `a ⊓ b = a * (a ↠ b)`. -/
theorem inf_mem (S : Subhoop H) {a b : H} (ha : a ∈ S) (hb : b ∈ S) : a ⊓ b ∈ S := by
  rw [inf_eq_mul_resid]; exact S.mul_mem ha (S.resid_mem ha hb)
/-- Automatic closure of any subhoop under lattice join `⊔`. -/
theorem sup_mem (S : Subhoop H) {a b : H} (ha : a ∈ S) (hb : b ∈ S) : a ⊔ b ∈ S := by
  rw [sup_eq_resid_resid_inf]
  exact S.inf_mem (S.resid_mem (S.resid_mem ha hb) hb) (S.resid_mem (S.resid_mem hb ha) ha)

/-- Induced `BasicHoop` structure on the subtype carrier `S` of any `Subhoop H`. -/
instance instBasicHoop (S : Subhoop H) : BasicHoop S where
  toLattice :=
    { toPartialOrder := Subtype.partialOrder _
      sup a b := ⟨a.1 ⊔ b.1, S.sup_mem a.2 b.2⟩
      le_sup_left a b := le_sup_left (a := a.1) (b := b.1)
      le_sup_right a b := le_sup_right (a := a.1) (b := b.1)
      sup_le a b c := sup_le (a := a.1) (b := b.1) (c := c.1)
      inf a b := ⟨a.1 ⊓ b.1, S.inf_mem a.2 b.2⟩
      inf_le_left a b := inf_le_left (a := a.1) (b := b.1)
      inf_le_right a b := inf_le_right (a := a.1) (b := b.1)
      le_inf a b c := le_inf (a := b.1) (b := c.1) (c := a.1) }
  toOrderTop :=
    { top := ⟨⊤, S.top_mem⟩
      le_top a := le_top (a := a.1) }
  toCommMonoid :=
    { one := ⟨1, S.one_mem⟩
      mul a b := ⟨a.1 * b.1, S.mul_mem a.2 b.2⟩
      mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
      one_mul a := Subtype.ext (one_mul a.1)
      mul_one a := Subtype.ext (mul_one a.1)
      mul_comm a b := Subtype.ext (mul_comm a.1 b.1) }
  one_eq_top := Subtype.ext one_eq_top
  resid a b := ⟨a.1 ↠ b.1, S.resid_mem a.2 b.2⟩
  le_resid_iff a b c := le_resid_iff a.1 b.1 c.1
  inf_eq_mul_resid a b := Subtype.ext (inf_eq_mul_resid a.1 b.1)
  resid_sup_resid a b := Subtype.ext (resid_sup_resid a.1 b.1)

@[simp] lemma coe_one (S : Subhoop H) : ((1 : S) : H) = 1 := rfl
@[simp] lemma coe_top (S : Subhoop H) : ((⊤ : S) : H) = ⊤ := rfl
@[simp, grind =]
lemma coe_mul (S : Subhoop H) (a b : S) : ((a * b : S) : H) = (a : H) * (b : H) := rfl
@[simp, grind =]
lemma coe_resid (S : Subhoop H) (a b : S) : ((a ↠ b : S) : H) = ((a : H) ↠ (b : H)) := rfl
@[simp, grind =]
lemma coe_inf (S : Subhoop H) (a b : S) : ((a ⊓ b : S) : H) = (a : H) ⊓ (b : H) := rfl
@[simp, grind =]
lemma coe_sup (S : Subhoop H) (a b : S) : ((a ⊔ b : S) : H) = (a : H) ⊔ (b : H) := rfl

/-- Canonical inclusion homomorphism `S → H` of a subhoop `S : Subhoop H`. -/
@[expose]
def subtype (S : Subhoop H) : BasicHoop.Hom S H where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_resid' _ _ := rfl

lemma subtype_def (S : Subhoop H) :
    S.subtype = ⟨Subtype.val, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl
@[simp, grind =] lemma subtype_apply (S : Subhoop H) (x : S) : S.subtype x = (x : H) := rfl
/-- The canonical inclusion `S.subtype` of a subhoop is injective. -/
lemma subtype_injective (S : Subhoop H) : Function.Injective S.subtype := Subtype.val_injective

/-- Greatest subhoop `⊤` (`Set.univ`) of a basic hoop `H`. -/
instance instTop : Top (Subhoop H) where
  top := ⟨Set.univ, trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Least subhoop `⊥` (`{1}`) of a basic hoop `H`. -/
instance instBot : Bot (Subhoop H) where
  bot := ⟨{1}, rfl, by rintro _ _ rfl rfl; exact mul_one 1,
    by rintro _ _ rfl rfl; exact resid_self 1⟩

@[simp] lemma mem_top (x : H) : x ∈ (⊤ : Subhoop H) := trivial
@[simp, grind =] lemma mem_bot {x : H} : x ∈ (⊥ : Subhoop H) ↔ x = 1 := Iff.rfl

/-- `⊤` and `⊥` bound all subhoops of `H`. -/
instance instBoundedOrder : BoundedOrder (Subhoop H) where
  le_top _ _ _ := trivial
  bot_le S _ hx := hx ▸ S.one_mem

end Subhoop

end MorphismsAndSubhoops

section ZeroFreeSubreducts

namespace BLAlgebra

/-- A `0`-free subreduct of a BL-algebra `L` is a subset of `L` containing `1` and closed under
monoid multiplication `*` and BL-residuation `BLAlgebra.resid` (not required to contain `0`). -/
structure ZeroFreeSubreduct (L : Type*) [BLAlgebra L] where
  /-- Underlying subset of `L`. -/
  carrier : Set L
  /-- The unit element `1` belongs to the subreduct. -/
  one_mem' : (1 : L) ∈ carrier
  /-- Closure under monoid multiplication `*`. -/
  mul_mem' : ∀ {a b : L}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Closure under BL-residuation `BLAlgebra.resid`. -/
  resid_mem' : ∀ {a b : L}, a ∈ carrier → b ∈ carrier → BLAlgebra.resid a b ∈ carrier

namespace ZeroFreeSubreduct

variable {L : Type*} [BLAlgebra L]

/-- `SetLike` coercion identifying a `0`-free subreduct `S` with its underlying set in `L`. -/
instance instSetLike : SetLike (ZeroFreeSubreduct L) L where
  coe S := S.carrier
  coe_injective | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

/-- `0`-free subreducts are partially ordered by set inclusion. -/
instance instPartialOrder : PartialOrder (ZeroFreeSubreduct L) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

@[ext] theorem ext {S T : ZeroFreeSubreduct L} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := SetLike.ext h
@[simp, grind =] lemma mem_carrier {S : ZeroFreeSubreduct L} {x : L} : x ∈ S.carrier ↔ x ∈ S :=
  Iff.rfl
@[simp, grind =] lemma mem_mk {s : Set L} {h₁ h₂ h₃} {x : L} :
    x ∈ (⟨s, h₁, h₂, h₃⟩ : ZeroFreeSubreduct L) ↔ x ∈ s := Iff.rfl

@[simp] lemma one_mem (S : ZeroFreeSubreduct L) : (1 : L) ∈ S := S.one_mem'
@[simp] lemma top_mem (S : ZeroFreeSubreduct L) : (⊤ : L) ∈ S :=
  BLAlgebra.one_eq_top (L := L) ▸ S.one_mem
/-- Closure of a `0`-free subreduct under monoid multiplication `*`. -/
lemma mul_mem (S : ZeroFreeSubreduct L) {a b : L} (ha : a ∈ S) (hb : b ∈ S) : a * b ∈ S :=
  S.mul_mem' ha hb
/-- Closure of a `0`-free subreduct under `BLAlgebra.resid`. -/
lemma resid_mem (S : ZeroFreeSubreduct L) {a b : L} (ha : a ∈ S) (hb : b ∈ S) :
    BLAlgebra.resid a b ∈ S := S.resid_mem' ha hb
/-- Automatic closure of any `0`-free subreduct under lattice meet `⊓`. -/
theorem inf_mem (S : ZeroFreeSubreduct L) {a b : L} (ha : a ∈ S) (hb : b ∈ S) : a ⊓ b ∈ S := by
  rw [BLAlgebra.inf_eq_mul_resid]; exact S.mul_mem ha (S.resid_mem ha hb)
/-- Automatic closure of any `0`-free subreduct under lattice join `⊔`. -/
theorem sup_mem (S : ZeroFreeSubreduct L) {a b : L} (ha : a ∈ S) (hb : b ∈ S) : a ⊔ b ∈ S := by
  rw [BLAlgebra.sup_eq_resid_resid_inf]
  exact S.inf_mem (S.resid_mem (S.resid_mem ha hb) hb) (S.resid_mem (S.resid_mem hb ha) ha)

/-- Canonical `BasicHoop` structure on any `0`-free subreduct `S` of a `BLAlgebra L`. -/
instance instBasicHoop (S : ZeroFreeSubreduct L) : BasicHoop S where
  toLattice :=
    { toPartialOrder := Subtype.partialOrder _
      sup a b := ⟨a.1 ⊔ b.1, S.sup_mem a.2 b.2⟩
      le_sup_left a b := le_sup_left (a := a.1) (b := b.1)
      le_sup_right a b := le_sup_right (a := a.1) (b := b.1)
      sup_le a b c := sup_le (a := a.1) (b := b.1) (c := c.1)
      inf a b := ⟨a.1 ⊓ b.1, S.inf_mem a.2 b.2⟩
      inf_le_left a b := inf_le_left (a := a.1) (b := b.1)
      inf_le_right a b := inf_le_right (a := a.1) (b := b.1)
      le_inf a b c := le_inf (a := b.1) (b := c.1) (c := a.1) }
  toOrderTop :=
    { top := ⟨⊤, S.top_mem⟩
      le_top a := le_top (a := a.1) }
  toCommMonoid :=
    { one := ⟨1, S.one_mem⟩
      mul a b := ⟨a.1 * b.1, S.mul_mem a.2 b.2⟩
      mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
      one_mul a := Subtype.ext (one_mul a.1)
      mul_one a := Subtype.ext (mul_one a.1)
      mul_comm a b := Subtype.ext (mul_comm a.1 b.1) }
  one_eq_top := Subtype.ext BLAlgebra.one_eq_top
  resid a b := ⟨BLAlgebra.resid a.1 b.1, S.resid_mem a.2 b.2⟩
  le_resid_iff a b c := BLAlgebra.le_resid_iff a.1 b.1 c.1
  inf_eq_mul_resid a b := Subtype.ext (BLAlgebra.inf_eq_mul_resid a.1 b.1)
  resid_sup_resid a b := Subtype.ext (BLAlgebra.resid_sup_resid a.1 b.1)

@[simp] lemma coe_one (S : ZeroFreeSubreduct L) : ((1 : S) : L) = 1 := rfl
@[simp] lemma coe_top (S : ZeroFreeSubreduct L) : ((⊤ : S) : L) = ⊤ := rfl
@[simp, grind =]
lemma coe_mul (S : ZeroFreeSubreduct L) (a b : S) : ((a * b : S) : L) = (a : L) * (b : L) := rfl
@[simp, grind =]
lemma coe_resid (S : ZeroFreeSubreduct L) (a b : S) :
    ((BasicHoop.resid a b : S) : L) = BLAlgebra.resid (a : L) (b : L) := rfl
@[simp, grind =]
lemma coe_inf (S : ZeroFreeSubreduct L) (a b : S) : ((a ⊓ b : S) : L) = (a : L) ⊓ (b : L) := rfl
@[simp, grind =]
lemma coe_sup (S : ZeroFreeSubreduct L) (a b : S) : ((a ⊔ b : S) : L) = (a : L) ⊔ (b : L) := rfl

/-- Canonical inclusion of a `0`-free subreduct `S` into `L`, bundled as a `BasicHoop.Hom` with
respect to `BLAlgebra.toBasicHoop L`. -/
@[expose]
def subtype (S : ZeroFreeSubreduct L) :
    @BasicHoop.Hom S L inferInstance (BLAlgebra.toBasicHoop L) :=
  @BasicHoop.Hom.mk S L inferInstance (BLAlgebra.toBasicHoop L)
    Subtype.val rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

lemma subtype_def (S : ZeroFreeSubreduct L) :
    S.subtype = @BasicHoop.Hom.mk S L inferInstance (BLAlgebra.toBasicHoop L)
      Subtype.val rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) := rfl
@[simp, grind =]
lemma subtype_apply (S : ZeroFreeSubreduct L) (x : S) : S.subtype x = (x : L) := rfl
/-- The inclusion `S.subtype` of a `0`-free subreduct is injective. -/
lemma subtype_injective (S : ZeroFreeSubreduct L) : Function.Injective S.subtype :=
  Subtype.val_injective

end ZeroFreeSubreduct

/-- The full `0`-free reduct `Set.univ` of a BL-algebra `L` as a `ZeroFreeSubreduct L`. -/
@[expose]
def fullZeroFreeSubreduct (L : Type*) [BLAlgebra L] : ZeroFreeSubreduct L where
  carrier := Set.univ
  one_mem' := trivial
  mul_mem' _ _ := trivial
  resid_mem' _ _ := trivial

lemma fullZeroFreeSubreduct_def (L : Type*) [BLAlgebra L] :
    fullZeroFreeSubreduct L = ⟨Set.univ, trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩ := rfl
@[simp]
lemma mem_fullZeroFreeSubreduct {L : Type*} [BLAlgebra L] (x : L) :
    x ∈ fullZeroFreeSubreduct L := trivial

end BLAlgebra

end ZeroFreeSubreducts

section LiftingAndWitnesses

namespace BasicHoop

/-- The ordinal-sum lifting `0 ⊕ H` of a type `H`, adjoining a new least element `zero` (`0`)
strictly below all elements `of a` (`a : H`). When `H` is a `BasicHoop`, `Lifting H` carries a
canonical `BLAlgebra` structure into which `H` embeds as a `0`-free subreduct. -/
inductive Lifting (H : Type*) where
  /-- Newly adjoined least and absorbing zero element `0`. -/
  | zero : Lifting H
  /-- Inclusion of an element `val : H` strictly above `zero`. -/
  | of (val : H) : Lifting H
  deriving DecidableEq

namespace Lifting

/-- The constructor `Lifting.of` is injective. -/
theorem of_injective {H : Type*} : Function.Injective (of : H → Lifting H) :=
  fun _ _ h ↦ Lifting.of.inj h

@[grind =]
lemma of_eq_of_iff {H : Type*} {a b : H} : (of a : Lifting H) = of b ↔ a = b :=
  of_injective.eq_iff

/-- Canonical zero element `zero` of `Lifting H`. -/
instance instZero {H : Type*} : Zero (Lifting H) := ⟨zero⟩

/-- Raw constructor `Lifting.zero` equals `(0 : Lifting H)`. -/
@[grind =] lemma zero_eq_zero {H : Type*} : (zero : Lifting H) = 0 := rfl
@[simp] lemma of_ne_zero {H : Type*} (a : H) : (of a : Lifting H) ≠ 0 := nofun
@[simp] lemma zero_ne_of {H : Type*} (a : H) : (0 : Lifting H) ≠ of a := nofun

/-- `Lifting H` is nontrivial whenever `H` is nonempty (`0 ≠ of a`). -/
instance instNontrivial {H : Type*} [Nonempty H] : Nontrivial (Lifting H) :=
  let ⟨a⟩ := ‹Nonempty H›
  ⟨0, of a, zero_ne_of a⟩

section BasicHoopLifting

variable {H : Type*} [BasicHoop H]

/-- Lattice structure on `Lifting H` placing `0` strictly below all elements `of a` (`a : H`). -/
instance instLattice : Lattice (Lifting H) where
  le | zero, _ => True | of _, zero => False | of a, of b => a ≤ b
  lt x y := (match x, y with | zero, _ => True | of _, zero => False | of a, of b => a ≤ b) ∧
    ¬ (match y, x with | zero, _ => True | of _, zero => False | of b, of a => b ≤ a)
  le_refl | zero => trivial | of a => le_refl a
  le_trans
    | zero, _, _, _, _ => trivial
    | of _, zero, _, h₁, _ => False.elim h₁
    | of _, of _, zero, _, h₂ => False.elim h₂
    | of _, of _, of _, h₁, h₂ => le_trans h₁ h₂
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm
    | zero, zero, _, _ => rfl
    | zero, of _, _, h₂ => False.elim h₂
    | of _, zero, h₁, _ => False.elim h₁
    | of _, of _, h₁, h₂ => congrArg of (le_antisymm h₁ h₂)
  sup | zero, y => y | of a, zero => of a | of a, of b => of (a ⊔ b)
  le_sup_left | zero, _ => trivial | of a, zero => le_refl a | of _, of _ => le_sup_left
  le_sup_right
    | zero, zero => trivial | zero, of b => le_refl b
    | of _, zero => trivial | of a, of b => le_sup_right (a := a) (b := b)
  sup_le
    | zero, zero, _, _, h₂ => h₂ | zero, of _, _, _, h₂ => h₂ | of _, zero, _, h₁, _ => h₁
    | of _, of _, zero, h₁, _ => h₁ | of _, of _, of _, h₁, h₂ => sup_le h₁ h₂
  inf | zero, _ => zero | of _, zero => zero | of a, of b => of (a ⊓ b)
  inf_le_left | zero, _ => trivial | of _, zero => trivial | of _, of _ => inf_le_left
  inf_le_right | zero, _ => trivial | of _, zero => trivial | of _, of _ => inf_le_right
  le_inf
    | zero, _, _, _, _ => trivial
    | of _, zero, _, h₁, _ => False.elim h₁
    | of _, of _, zero, _, h₂ => False.elim h₂
    | of _, of _, of _, h₁, h₂ => le_inf h₁ h₂

/-- Bounded-order structure on `Lifting H` with `⊥ = 0` and `⊤ = of 1`. -/
instance instBoundedOrder : BoundedOrder (Lifting H) where
  bot := zero
  bot_le _ := trivial
  top := of 1
  le_top | zero => trivial | of a => le_one a

/-- Commutative monoid structure on `Lifting H` extending `H` with absorbing zero `0`. -/
instance instCommMonoid : CommMonoid (Lifting H) where
  one := of 1
  mul | zero, _ => zero | of _, zero => zero | of a, of b => of (a * b)
  mul_assoc
    | zero, _, _ | of _, zero, _ | of _, of _, zero => rfl
    | of a, of b, of c => congrArg of (mul_assoc a b c)
  one_mul | zero => rfl | of a => congrArg of (one_mul a)
  mul_one | zero => rfl | of a => congrArg of (mul_one a)
  mul_comm
    | zero, zero | zero, of _ | of _, zero => rfl
    | of a, of b => congrArg of (mul_comm a b)

/-- Canonical `BLAlgebra` structure on the lifting `Lifting H` (`0 ⊕ H`) of any `BasicHoop H`. -/
instance instBLAlgebra : BLAlgebra (Lifting H) where
  zero_eq_bot := rfl
  one_eq_top := rfl
  resid | zero, _ => of 1 | of _, zero => zero | of a, of b => of (a ↠ b)
  le_resid_iff
    | zero, _, zero | of _, zero, zero | of _, of _, zero => ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
    | zero, _, of c => ⟨fun _ ↦ trivial, fun _ ↦ le_one c⟩
    | of _, zero, of _ => Iff.rfl
    | of a, of b, of c => le_resid_iff a b c
  inf_eq_mul_resid | zero, _ | of _, zero => rfl | of a, of b => congrArg of (inf_eq_mul_resid a b)
  resid_sup_resid
    | zero, zero => congrArg of (sup_idem (1 : H))
    | zero, of _ | of _, zero => rfl
    | of a, of b => congrArg of (resid_sup_resid a b)

/-- Canonical `BasicHoop` instance on `Lifting H` agreeing definitionally with `instBLAlgebra`. -/
instance instBasicHoop : BasicHoop (Lifting H) := BLAlgebra.toBasicHoop (Lifting H)

/-- `0` is the least element of `Lifting H`. -/
lemma zero_le (x : Lifting H) : 0 ≤ x := BLAlgebra.zero_le x
@[simp, grind =] lemma of_le_of_iff {a b : H} : (of a : Lifting H) ≤ of b ↔ a ≤ b := Iff.rfl
/-- No lifted element `of a` lies below `0`. -/
lemma not_of_le_zero (a : H) : ¬ (of a : Lifting H) ≤ 0 := id
@[simp, grind =] lemma of_one : (of (1 : H) : Lifting H) = 1 := rfl
@[simp, grind =] lemma of_top : (of (⊤ : H) : Lifting H) = ⊤ := congrArg of one_eq_top.symm
@[simp, grind =] lemma bot_eq_zero : (⊥ : Lifting H) = 0 := rfl
@[simp, grind =] lemma of_mul_of (a b : H) : (of a : Lifting H) * of b = of (a * b) := rfl
/-- Right absorption of `0` for multiplication in `Lifting H`. -/
lemma mul_zero (x : Lifting H) : x * 0 = 0 := BLAlgebra.mul_zero x
/-- Left absorption of `0` for multiplication in `Lifting H`. -/
lemma zero_mul (x : Lifting H) : 0 * x = 0 := BLAlgebra.zero_mul x
@[simp, grind =] lemma of_inf_of (a b : H) : (of a : Lifting H) ⊓ of b = of (a ⊓ b) := rfl
@[simp, grind =] lemma of_sup_of (a b : H) : (of a : Lifting H) ⊔ of b = of (a ⊔ b) := rfl
/-- Left meet with `0` in `Lifting H`. -/
@[grind =] lemma zero_inf (x : Lifting H) : (0 : Lifting H) ⊓ x = 0 := rfl
/-- Right meet with `0` in `Lifting H`. -/
@[grind =] lemma inf_zero (x : Lifting H) : x ⊓ (0 : Lifting H) = 0 := by cases x <;> rfl
/-- Left join with `0` in `Lifting H`. -/
@[grind =] lemma zero_sup (x : Lifting H) : (0 : Lifting H) ⊔ x = x := rfl
/-- Right join with `0` in `Lifting H`. -/
@[grind =] lemma sup_zero (x : Lifting H) : x ⊔ (0 : Lifting H) = x := by cases x <;> rfl
/-- `BLAlgebra.resid` and `BasicHoop.resid` coincide definitionally on `Lifting H`. -/
lemma blResid_eq_resid (x y : Lifting H) : BLAlgebra.resid x y = (x ↠ y) := rfl
@[simp, grind =]
lemma blResid_of_of (a b : H) :
    BLAlgebra.resid (of a : Lifting H) (of b) = of (a ↠ b) := rfl
@[simp, grind =]
lemma blResid_of_zero (a : H) : BLAlgebra.resid (of a : Lifting H) 0 = 0 := rfl
/-- Residuation of lifted elements in `Lifting H`. -/
@[grind =] lemma of_resid_of (a b : H) : ((of a : Lifting H) ↠ of b) = of (a ↠ b) := rfl
/-- Residuation of any lifted element `of a` into `0` equals `0` in `Lifting H`. -/
@[grind =] lemma of_resid_zero (a : H) : ((of a : Lifting H) ↠ 0) = 0 := rfl
/-- Residuation from `0` into any element `x` equals `1` in `Lifting H`. -/
@[grind =] lemma zero_resid (x : Lifting H) : ((0 : Lifting H) ↠ x) = 1 := rfl
@[simp, grind =] lemma neg_of (a : H) : BLAlgebra.neg (of a : Lifting H) = 0 := rfl

variable (H) in
/-- Canonical injective hoop homomorphism `H → Lifting H` embedding `H` into `Lifting H`. -/
@[expose]
def ofHom : Hom H (Lifting H) where
  toFun := of
  map_one' := rfl
  map_mul' _ _ := rfl
  map_resid' _ _ := rfl

lemma ofHom_def : ofHom H = ⟨of, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ := rfl
@[simp, grind =] lemma ofHom_apply (a : H) : ofHom H a = of a := rfl
/-- `Lifting.ofHom H` is injective. -/
theorem ofHom_injective : Function.Injective (ofHom H) := of_injective

variable (H) in
/-- The nonzero locus `Set.range Lifting.of` of `Lifting H` as a `0`-free subreduct of the
BL-algebra `Lifting H`. -/
@[expose]
def rangeSubreduct : BLAlgebra.ZeroFreeSubreduct (Lifting H) where
  carrier := Set.range of
  one_mem' := ⟨1, rfl⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, rfl⟩
  resid_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ↠ b, rfl⟩

lemma mem_rangeSubreduct_iff_exists {x : Lifting H} : x ∈ rangeSubreduct H ↔ ∃ a : H, of a = x :=
  Iff.rfl

@[simp, grind =]
lemma mem_rangeSubreduct_iff {x : Lifting H} : x ∈ rangeSubreduct H ↔ x ≠ 0 := by
  cases x with
  | zero =>
    rw [zero_eq_zero, mem_rangeSubreduct_iff_exists]
    simp
  | of a =>
    rw [mem_rangeSubreduct_iff_exists]
    exact ⟨fun _ ↦ of_ne_zero a, fun _ ↦ ⟨a, rfl⟩⟩

/-- `0` does not belong to `Lifting.rangeSubreduct H`. -/
lemma zero_notMem_rangeSubreduct : (0 : Lifting H) ∉ rangeSubreduct H := by simp

variable (H) in
/-- Every basic hoop `H` is isomorphic via `Lifting.of` to the `0`-free subreduct
`Lifting.rangeSubreduct H` of the BL-algebra `Lifting H`. -/
@[expose]
noncomputable def equivRangeSubreduct : BasicHoop.Equiv H (rangeSubreduct H) where
  toEquiv := _root_.Equiv.ofInjective of of_injective
  map_one' :=
    Subtype.ext (congrArg Subtype.val (_root_.Equiv.ofInjective_apply of of_injective 1))
  map_mul' a b := Subtype.ext <| by
    change ((_root_.Equiv.ofInjective of of_injective (a * b) : rangeSubreduct H) : Lifting H) =
      ((_root_.Equiv.ofInjective of of_injective a : rangeSubreduct H) : Lifting H) *
        ((_root_.Equiv.ofInjective of of_injective b : rangeSubreduct H) : Lifting H)
    simp only [_root_.Equiv.ofInjective_apply, of_mul_of]
  map_resid' a b := Subtype.ext <| by
    change ((_root_.Equiv.ofInjective of of_injective (a ↠ b) : rangeSubreduct H) : Lifting H) =
      BLAlgebra.resid
        ((_root_.Equiv.ofInjective of of_injective a : rangeSubreduct H) : Lifting H)
        ((_root_.Equiv.ofInjective of of_injective b : rangeSubreduct H) : Lifting H)
    simp only [_root_.Equiv.ofInjective_apply, blResid_of_of]

@[simp, grind =]
lemma coe_equivRangeSubreduct_apply (a : H) :
    ((equivRangeSubreduct H a : rangeSubreduct H) : Lifting H) = of a :=
  congrArg Subtype.val (_root_.Equiv.ofInjective_apply of of_injective a)

end BasicHoopLifting

end Lifting

/-- Non-vacuity witness: there exists a nontrivial basic hoop possessing no least element
(`ResiduatedLattice.NonposIntRL`). -/
theorem exists_nontrivial_without_least :
    ∃ (H : Type) (inst : BasicHoop H),
      Nontrivial H ∧ ¬ ∃ b : H, ∀ x : H, @LE.le H inst.toLattice.toPartialOrder.toLE b x :=
  ⟨_root_.ResiduatedLattice.NonposIntRL, inferInstance, inferInstance,
    ResiduatedLattice.NonposIntRL.not_exists_least⟩

/-- Non-vacuity and separation witness on `Lifting ResiduatedLattice.NonposIntRL`: adjoining `0` to
`NonposIntRL` yields a nontrivial `BLAlgebra` whose negation is non-involutive
(`neg (neg x) ≠ x`), whose multiplication is non-idempotent (`x * x ≠ x`), and whose lifted hoop
`rangeSubreduct` is a proper `0`-free subreduct strictly smaller than `fullZeroFreeSubreduct`. -/
theorem Lifting.exists_nonInvolutive_nonIdempotent_properSubreduct :
    ∃ x : Lifting _root_.ResiduatedLattice.NonposIntRL,
      BLAlgebra.neg (BLAlgebra.neg x) ≠ x ∧ x * x ≠ x ∧
        Lifting.rangeSubreduct _root_.ResiduatedLattice.NonposIntRL ≠
          BLAlgebra.fullZeroFreeSubreduct (Lifting _root_.ResiduatedLattice.NonposIntRL) := by
  let a : _root_.ResiduatedLattice.NonposIntRL := ⟨-1, by decide⟩
  refine ⟨Lifting.of a, ?_, ?_, ?_⟩
  · rw [Lifting.neg_of, BLAlgebra.neg_zero, ← Lifting.of_one, ne_eq, Lifting.of_eq_of_iff]
    intro h
    exact absurd (congrArg Subtype.val h) (by decide)
  · rw [Lifting.of_mul_of, ne_eq, Lifting.of_eq_of_iff]
    intro h
    exact absurd (congrArg Subtype.val h) (by decide)
  · intro h
    have hmem : (0 : Lifting _root_.ResiduatedLattice.NonposIntRL) ∈
        Lifting.rangeSubreduct _root_.ResiduatedLattice.NonposIntRL := by
      rw [h]; exact BLAlgebra.mem_fullZeroFreeSubreduct 0
    exact Lifting.zero_notMem_rangeSubreduct hmem

end BasicHoop

namespace ResiduatedLattice.NonposIntRL

open _root_.ResiduatedLattice (NonposIntRL)

/-- The even non-positive integers `{2k | k ≤ 0}` as a proper nontrivial subhoop of
`NonposIntRL`. -/
@[expose]
def evenSubhoop : Subhoop NonposIntRL where
  carrier := {z : NonposIntRL | 2 ∣ z.1}
  one_mem' := ⟨0, rfl⟩
  mul_mem' {a b} := fun ⟨k, hk⟩ ⟨m, hm⟩ ↦ ⟨k + m, by change a.1 + b.1 = _; omega⟩
  resid_mem' {a b} := fun ⟨k, hk⟩ ⟨m, hm⟩ ↦ by
    change 2 ∣ (-a.1 + b.1) ⊓ 0
    by_cases hle : -a.1 + b.1 ≤ 0
    · rw [min_eq_left hle]; exact ⟨-k + m, by omega⟩
    · rw [min_eq_right (le_of_not_ge hle)]; exact ⟨0, rfl⟩

/-- `evenSubhoop` lies strictly between `⊥` (`{1}`) and `⊤` (`Set.univ`) in
`Subhoop NonposIntRL`. -/
theorem bot_lt_evenSubhoop_and_lt_top :
    (⊥ : Subhoop NonposIntRL) < evenSubhoop ∧ evenSubhoop < ⊤ := by
  refine ⟨lt_of_le_of_ne bot_le ?_, lt_of_le_of_ne le_top ?_⟩
  · intro h
    have hmem : (⟨-2, by decide⟩ : NonposIntRL) ∈ (⊥ : Subhoop NonposIntRL) := by
      rw [h]; exact ⟨-1, rfl⟩
    have heq := congrArg Subtype.val ((Subhoop.mem_bot (H := NonposIntRL)).mp hmem)
    exact absurd heq (by decide)
  · intro h
    have hmem : (⟨-1, by decide⟩ : NonposIntRL) ∈ evenSubhoop := by rw [h]; trivial
    rcases hmem with ⟨k, hk : (-1 : ℤ) = 2 * k⟩
    omega

end ResiduatedLattice.NonposIntRL

namespace BasicHoop.Hom

open _root_.ResiduatedLattice (NonposIntRL)

/-- Non-vacuity witness: `BasicHoop.Hom (NonposIntRL × NonposIntRL) NonposIntRL` is nontrivial
(projections `fst` and `snd` are distinct hoop homomorphisms on an unbounded basic hoop). -/
scoped instance instNontrivialProdNonposIntRL :
    Nontrivial (BasicHoop.Hom (NonposIntRL × NonposIntRL) NonposIntRL) where
  exists_pair_ne :=
    ⟨BasicHoop.Hom.fst _ _, BasicHoop.Hom.snd _ _, fun h ↦ by
      have hval :=
        DFunLike.congr_fun h ((⟨0, le_rfl⟩ : NonposIntRL), (⟨-1, by decide⟩ : NonposIntRL))
      exact absurd (congrArg Subtype.val hval) (by decide)⟩

end BasicHoop.Hom

namespace BasicHoop.Equiv

open _root_.ResiduatedLattice (NonposIntRL)

/-- Non-vacuity witness: `BasicHoop.Equiv (NonposIntRL × NonposIntRL) (NonposIntRL × NonposIntRL)`
is nontrivial (identity and coordinate swap are distinct hoop automorphisms). -/
scoped instance instNontrivialProdNonposIntRL :
    Nontrivial (BasicHoop.Equiv (NonposIntRL × NonposIntRL) (NonposIntRL × NonposIntRL)) where
  exists_pair_ne :=
    ⟨BasicHoop.Equiv.refl _,
      { toEquiv := _root_.Equiv.prodComm _ _
        map_one' := rfl
        map_mul' _ _ := rfl
        map_resid' _ _ := rfl },
      fun h ↦ by
        have hval := congrArg (fun p ↦ p.1.1)
          (DFunLike.congr_fun h ((⟨0, le_rfl⟩ : NonposIntRL), (⟨-1, by decide⟩ : NonposIntRL)))
        exact absurd hval (by decide)⟩

end BasicHoop.Equiv

end LiftingAndWitnesses

end PaperLib
