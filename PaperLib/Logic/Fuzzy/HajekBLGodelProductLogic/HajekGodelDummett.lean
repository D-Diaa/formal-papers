module

public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import PaperLib.Order.Lattice.ResiduatedTriangularNorm
public import PaperLib.Logic.Intuitionistic.Hypersequent
public import PaperLib.Logic.NonClassical.MVAlgebra

import PaperLib.Order.Lattice.TriangularNorm
import PaperLib.Order.Lattice.TriangularNormDuality
import PaperLib.Order.Lattice.ResiduatedLattice
import PaperLib.Logic.ManyValued.FuzzyImplication
import PaperLib.Order.Lattice.GluedOrdinalSum
import PaperLib.Order.Heyting.Subdirect
import PaperLib.Order.Heyting.Term
import PaperLib.Logic.Intuitionistic.Lindenbaum
import PaperLib.Logic.Intuitionistic.Kripke
import PaperLib.Logic.Intuitionistic.Intermediate
import Mathlib.Order.Zorn
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.TFAE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Heyting.Hom
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Set.Countable
import Mathlib.Basic.Countable.Defs
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Data.Quot

/-!
# Hajek's BL-Algebras, Prime Filter Subdirect Representation, and Godel-Dummett Completeness

This module formalizes three pillars of Basic Logic (`BL`) and Godel-Dummett logic (`GD`) in
`Logic.EliasHajekSambin` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
(see companion `HajekOrdinalSum` for ordinal-sum closure of BL-chains):

1. `HajekBLAlgebra` as a divisible, prelinear, integral commutative bounded residuated lattice,
   subvarieties (`IsMVBL`, `IsGodelBL`, `IsProductBL`) bridged to `MVAlgebra` and
   `HeytingAlgebra`, and continuous t-norm algebras `TNormAlg T` with pairwise non-isomorphism of
   Lukasiewicz, Godel, and Product algebras.
2. Prime deductive filters, linearity of their quotient chains, prime filter separation, and the
   Birkhoff-Hajek subdirect representation theorem (`blAlgebra_subdirect_chains`).
3. Completeness of Godel-Dummett logic (`IntFormula.GDProvable`) over `[0, 1]_G`.
-/

public section

namespace Logic.EliasHajekSambin

/-! ## Section 1: Hajek's BL-Algebras, Subvarieties, and Continuous t-Norms -/

/-- A Hajek BL-algebra: a commutative integral bounded residuated lattice satisfying
divisibility (`a ⊓ b = a * (a ⇨ b)`) and prelinearity (`(a ⇨ b) ⊔ (b ⇨ a) = ⊤`). -/
class HajekBLAlgebra (L : Type*) extends CommResiduatedLattice L, BoundedOrder L where
  one_eq_top : (1 : L) = ⊤
  inf_eq_mul_himp : ∀ a b : L, a ⊓ b = a * (a ⇨ b)
  himp_sup_himp : ∀ a b : L, (a ⇨ b) ⊔ (b ⇨ a) = ⊤

section BasicIdentities

namespace HajekBLAlgebra

variable {L : Type*} [HajekBLAlgebra L]

/-- Residual negation `¬x := x ⇨ ⊥` in a BL-algebra. -/
@[expose] def neg (x : L) : L := x ⇨ ⊥

theorem neg_def : (neg : L → L) = fun x ↦ x ⇨ ⊥ := rfl

theorem neg_apply (x : L) : neg x = x ⇨ ⊥ := rfl

@[simp] theorem le_one (x : L) : x ≤ (1 : L) := one_eq_top (L := L) ▸ le_top

theorem le_himp_iff {x y z : L} : y ≤ x ⇨ z ↔ x * y ≤ z :=
  CommResiduatedLattice.mul_le_iff_le_himp.symm

@[simp] theorem himp_eq_top_iff {x y : L} : x ⇨ y = ⊤ ↔ x ≤ y := by
  rw [← one_eq_top (L := L), le_antisymm_iff]; simp [CommResiduatedLattice.one_le_himp_iff]

@[simp] theorem himp_self (x : L) : x ⇨ x = ⊤ := himp_eq_top_iff.mpr le_rfl

@[simp] theorem top_himp (x : L) : (⊤ : L) ⇨ x = x := by
  rw [← one_eq_top (L := L), CommResiduatedLattice.one_himp]

@[simp] theorem himp_top (x : L) : x ⇨ (⊤ : L) = ⊤ := himp_eq_top_iff.mpr le_top

@[simp] theorem bot_himp (x : L) : (⊥ : L) ⇨ x = ⊤ := himp_eq_top_iff.mpr bot_le

@[simp] theorem neg_bot : neg (⊥ : L) = ⊤ := bot_himp ⊥

@[simp] theorem neg_top : neg (⊤ : L) = ⊥ := by simp [neg_apply]

theorem mul_le_left (x y : L) : x * y ≤ x :=
  (ResiduatedLattice.mul_mono le_rfl (le_one y)).trans_eq (mul_one x)

theorem mul_le_right (x y : L) : x * y ≤ y := mul_comm x y ▸ mul_le_left y x

theorem mul_le_inf (x y : L) : x * y ≤ x ⊓ y := le_inf (mul_le_left x y) (mul_le_right x y)

@[simp] theorem mul_bot (x : L) : x * ⊥ = ⊥ := le_bot_iff.mp (mul_le_right x ⊥)

theorem himp_himp_eq_mul_himp (x y z : L) : x ⇨ (y ⇨ z) = (x * y) ⇨ z := by
  simpa [CommResiduatedLattice.ldiv_eq_himp, mul_comm] using (ResiduatedLattice.ldiv_ldiv y x z)

theorem himp_himp_comm (x y z : L) : x ⇨ (y ⇨ z) = y ⇨ (x ⇨ z) := by
  rw [himp_himp_eq_mul_himp, mul_comm, ← himp_himp_eq_mul_himp]

theorem le_neg_neg (x : L) : x ≤ neg (neg x) :=
  le_himp_iff.mpr (CommResiduatedLattice.himp_mul_le x ⊥)

theorem himp_inf (x y z : L) : x ⇨ (y ⊓ z) = (x ⇨ y) ⊓ (x ⇨ z) := by
  simpa [CommResiduatedLattice.ldiv_eq_himp] using (ResiduatedLattice.ldiv_inf x y z)

theorem sup_himp (x y z : L) : (x ⊔ y) ⇨ z = (x ⇨ z) ⊓ (y ⇨ z) := by
  simpa [CommResiduatedLattice.ldiv_eq_himp] using (ResiduatedLattice.sup_ldiv x y z)

theorem mul_sup (x y z : L) : x * (y ⊔ z) = (x * y) ⊔ (x * z) := ResiduatedLattice.mul_sup x y z

theorem sup_mul (x y z : L) : (x ⊔ y) * z = (x * z) ⊔ (y * z) := ResiduatedLattice.sup_mul x y z

private theorem bl_sup_mul_himp_le {y z : L} : (y ⊔ z) * (y ⇨ z) ≤ z :=
  (sup_mul y z (y ⇨ z)).symm ▸ sup_le (CommResiduatedLattice.mul_himp_le y z) (mul_le_left z _)

/-- Distributivity of `⊓` over `⊔` in any BL-algebra. -/
theorem inf_sup_left (x y z : L) : x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left x le_sup_left) (inf_le_inf_left x le_sup_right))
  have h1 : (x ⊓ (y ⊔ z)) * (y ⇨ z) ≤ x ⊓ z := le_inf ((mul_le_left _ _).trans inf_le_left)
    ((ResiduatedLattice.mul_mono inf_le_right le_rfl).trans bl_sup_mul_himp_le)
  have h2 : (x ⊓ (y ⊔ z)) * (z ⇨ y) ≤ x ⊓ y := le_inf ((mul_le_left _ _).trans inf_le_left)
    ((ResiduatedLattice.mul_mono inf_le_right le_rfl).trans (sup_comm y z ▸ bl_sup_mul_himp_le))
  calc x ⊓ (y ⊔ z) = (x ⊓ (y ⊔ z)) * ((y ⇨ z) ⊔ (z ⇨ y)) := by
        rw [himp_sup_himp, ← one_eq_top (L := L), mul_one]
    _ = ((x ⊓ (y ⊔ z)) * (y ⇨ z)) ⊔ ((x ⊓ (y ⊔ z)) * (z ⇨ y)) := mul_sup _ _ _
    _ ≤ (x ⊓ y) ⊔ (x ⊓ z) := sup_le (h1.trans le_sup_right) (h2.trans le_sup_left)

theorem sup_pow_eq_top_of_sup_eq_top {u v : L} (h : u ⊔ v = ⊤) (n m : ℕ) :
    u ^ n ⊔ v ^ m = ⊤ := by
  have step : ∀ a b c : L, a ⊔ b = ⊤ → a ⊔ c = ⊤ → a ⊔ (b * c) = ⊤ := fun a b c hab hac ↦
    top_le_iff.mp <| calc
      ⊤ = (a ⊔ b) * (a ⊔ c) := by rw [hab, hac, ← one_eq_top (L := L), mul_one]
      _ = (a * a ⊔ a * c) ⊔ (b * a ⊔ b * c) := by rw [sup_mul, mul_sup, mul_sup]
      _ ≤ a ⊔ (b * c) := sup_le (sup_le ((mul_le_left _ _).trans le_sup_left)
          ((mul_le_left _ _).trans le_sup_left))
        (sup_le ((mul_le_right _ _).trans le_sup_left) le_sup_right)
  have h1 : ∀ k : ℕ, u ⊔ v ^ k = ⊤ := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, one_eq_top (L := L), sup_top_eq]
    | succ k ih => rw [pow_succ]; exact step u (v ^ k) v ih h
  induction n with
  | zero => rw [pow_zero, one_eq_top (L := L), top_sup_eq]
  | succ n ih =>
    rw [pow_succ, sup_comm]
    exact step (v ^ m) (u ^ n) u (sup_comm (v ^ m) _ ▸ ih) (sup_comm (v ^ m) _ ▸ h1 m)

end HajekBLAlgebra

end BasicIdentities

/-- Characterization of the BL axioms inside a `CommResiduatedLattice` with `BoundedOrder`:
integrality, divisibility (`a ≤ b → ∃ c, b * c = a`), and prelinearity. -/
theorem hajekBLAlgebra_iff_commResiduatedLattice (L : Type*) [CommResiduatedLattice L]
    [BoundedOrder L] :
    ((1 : L) = ⊤ ∧ (∀ a b : L, a ⊓ b = a * (a ⇨ b)) ∧
        (∀ a b : L, (a ⇨ b) ⊔ (b ⇨ a) = ⊤)) ↔
      (∀ x : L, x ≤ 1) ∧ (∀ a b : L, a ≤ b → ∃ c : L, b * c = a) ∧
      (∀ a b : L, (a ⇨ b) ⊔ (b ⇨ a) = ⊤) := by
  refine ⟨fun ⟨hone, hdiv, hpre⟩ ↦ ⟨fun _ ↦ hone ▸ le_top,
      fun a b hab ↦ ⟨b ⇨ a, by rw [← hdiv, inf_eq_right.mpr hab]⟩, hpre⟩,
    fun ⟨hint, hdiv, hpre⟩ ↦ ⟨le_antisymm le_top (hint ⊤), fun a b ↦ ?_, hpre⟩⟩
  obtain ⟨c, hc⟩ := hdiv (a ⊓ b) a inf_le_left
  have hcb : c ≤ a ⇨ b := by rw [← CommResiduatedLattice.mul_le_iff_le_himp, hc]; exact inf_le_right
  exact le_antisymm (hc ▸ ResiduatedLattice.mul_mono le_rfl hcb)
    (le_inf ((ResiduatedLattice.mul_mono le_rfl (hint _)).trans (by rw [mul_one]))
      (CommResiduatedLattice.mul_himp_le a b))

/-- Construct a `HajekBLAlgebra` from an integral, divisible, prelinear
`CommResiduatedLattice` with `BoundedOrder`. -/
@[instance_reducible]
def HajekBLAlgebra.ofCommResiduatedLattice (L : Type*) [CommResiduatedLattice L] [BoundedOrder L]
    (hint : ∀ x : L, x ≤ 1) (hdiv : ∀ a b : L, a ≤ b → ∃ c : L, b * c = a)
    (hpre : ∀ a b : L, (a ⇨ b) ⊔ (b ⇨ a) = ⊤) : HajekBLAlgebra L :=
  let h := (hajekBLAlgebra_iff_commResiduatedLattice L).mpr ⟨hint, hdiv, hpre⟩
  { one_eq_top := h.1, inf_eq_mul_himp := h.2.1, himp_sup_himp := h.2.2 }

/-- BL-algebra homomorphisms preserving `⊥`, `⊤` (`= 1`), `⊓`, `⊔`, `*`, and `⇨`. -/
structure HajekBLHom (L M : Type*) [HajekBLAlgebra L] [HajekBLAlgebra M] where
  /-- Underlying function of a BL-homomorphism. -/
  toFun : L → M
  map_bot' : toFun ⊥ = ⊥
  map_top' : toFun ⊤ = ⊤
  map_inf' : ∀ a b : L, toFun (a ⊓ b) = toFun a ⊓ toFun b
  map_sup' : ∀ a b : L, toFun (a ⊔ b) = toFun a ⊔ toFun b
  map_mul' : ∀ a b : L, toFun (a * b) = toFun a * toFun b
  map_himp' : ∀ a b : L, toFun (a ⇨ b) = toFun a ⇨ toFun b

instance {L M : Type*} [HajekBLAlgebra L] [HajekBLAlgebra M] : FunLike (HajekBLHom L M) L M :=
  { coe := fun f ↦ f.toFun, coe_injective := fun f g h ↦ by cases f; cases g; congr }

namespace HajekBLHom

/-- Identity BL-homomorphism. -/
@[expose] def id (L : Type*) [HajekBLAlgebra L] : HajekBLHom L L :=
  { toFun := _root_.id, map_bot' := rfl, map_top' := rfl,
    map_inf' _ _ := rfl, map_sup' _ _ := rfl, map_mul' _ _ := rfl, map_himp' _ _ := rfl }

variable {L M N : Type*} [HajekBLAlgebra L] [HajekBLAlgebra M] [HajekBLAlgebra N]

@[ext] theorem ext {f g : HajekBLHom L M} (h : ∀ x : L, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem map_bot (f : HajekBLHom L M) : f ⊥ = ⊥ := f.map_bot'

@[simp] theorem map_top (f : HajekBLHom L M) : f ⊤ = ⊤ := f.map_top'

@[simp] theorem map_inf (f : HajekBLHom L M) (a b : L) : f (a ⊓ b) = f a ⊓ f b := f.map_inf' a b

@[simp] theorem map_sup (f : HajekBLHom L M) (a b : L) : f (a ⊔ b) = f a ⊔ f b := f.map_sup' a b

@[simp] theorem map_mul (f : HajekBLHom L M) (a b : L) : f (a * b) = f a * f b := f.map_mul' a b

@[simp] theorem map_himp (f : HajekBLHom L M) (a b : L) : f (a ⇨ b) = f a ⇨ f b := f.map_himp' a b

@[simp] theorem map_neg (f : HajekBLHom L M) (a : L) :
    f (HajekBLAlgebra.neg a) = HajekBLAlgebra.neg (f a) := by simp [HajekBLAlgebra.neg_apply]

@[simp] theorem id_apply (a : L) : HajekBLHom.id L a = a := rfl

/-- Composition of BL-homomorphisms. -/
@[expose] def comp (g : HajekBLHom M N) (f : HajekBLHom L M) : HajekBLHom L N :=
  { toFun := g ∘ f, map_bot' := by simp, map_top' := by simp,
    map_inf' _ _ := by simp, map_sup' _ _ := by simp,
    map_mul' _ _ := by simp, map_himp' _ _ := by simp }

@[simp] theorem comp_apply (g : HajekBLHom M N) (f : HajekBLHom L M) (a : L) :
    g.comp f a = g (f a) := rfl

end HajekBLHom

/-- BL-algebra isomorphisms. -/
structure HajekBLEquiv (L M : Type*) [HajekBLAlgebra L] [HajekBLAlgebra M] extends L ≃ M where
  map_bot' : toFun ⊥ = ⊥
  map_top' : toFun ⊤ = ⊤
  map_inf' : ∀ a b : L, toFun (a ⊓ b) = toFun a ⊓ toFun b
  map_sup' : ∀ a b : L, toFun (a ⊔ b) = toFun a ⊔ toFun b
  map_mul' : ∀ a b : L, toFun (a * b) = toFun a * toFun b
  map_himp' : ∀ a b : L, toFun (a ⇨ b) = toFun a ⇨ toFun b

instance {L M : Type*} [HajekBLAlgebra L] [HajekBLAlgebra M] :
    EquivLike (HajekBLEquiv L M) L M :=
  { coe := fun e ↦ e.toFun, inv := fun e ↦ e.invFun, left_inv := fun e ↦ e.left_inv,
    right_inv := fun e ↦ e.right_inv,
    coe_injective' := fun e₁ e₂ h₁ _ ↦ by
      cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁ }

namespace HajekBLEquiv

variable {L M : Type*} [HajekBLAlgebra L] [HajekBLAlgebra M]

/-- Underlying forward BL-homomorphism of a BL-equivalence. -/
@[expose] def toHajekBLHom (e : HajekBLEquiv L M) : HajekBLHom L M :=
  { toFun := e, map_bot' := e.map_bot', map_top' := e.map_top', map_inf' := e.map_inf',
    map_sup' := e.map_sup', map_mul' := e.map_mul', map_himp' := e.map_himp' }

@[simp] theorem toHajekBLHom_apply (e : HajekBLEquiv L M) (x : L) : e.toHajekBLHom x = e x := rfl

theorem surjective (e : HajekBLEquiv L M) : Function.Surjective e := EquivLike.surjective e

theorem injective (e : HajekBLEquiv L M) : Function.Injective e := EquivLike.injective e

private theorem symm_op {opL : L → L → L} {opM : M → M → M} (e : HajekBLEquiv L M)
    (hop : ∀ x y : L, e.toFun (opL x y) = opM (e.toFun x) (e.toFun y)) (a b : M) :
    e.toEquiv.symm (opM a b) = opL (e.toEquiv.symm a) (e.toEquiv.symm b) :=
  e.injective <| (e.toEquiv.apply_symm_apply (opM a b)).trans <|
    (congrArg₂ opM (e.toEquiv.apply_symm_apply a).symm
      (e.toEquiv.apply_symm_apply b).symm).trans (hop _ _).symm

/-- Inverse of a BL-equivalence. -/
def symm (e : HajekBLEquiv L M) : HajekBLEquiv M L :=
  { toEquiv := e.toEquiv.symm,
    map_bot' := e.injective ((e.toEquiv.apply_symm_apply ⊥).trans e.map_bot'.symm),
    map_top' := e.injective ((e.toEquiv.apply_symm_apply ⊤).trans e.map_top'.symm),
    map_inf' := symm_op e e.map_inf', map_sup' := symm_op e e.map_sup',
    map_mul' := symm_op e e.map_mul', map_himp' := symm_op e e.map_himp' }

end HajekBLEquiv

/-! ### Subvarieties: MV, Godel, and Product BL-Algebras -/

/-- MV-algebras inside BL-algebras: involutive double negation `¬¬x = x`. -/
def IsMVBL (L : Type*) [HajekBLAlgebra L] : Prop :=
  ∀ x : L, HajekBLAlgebra.neg (HajekBLAlgebra.neg x) = x

/-- Godel algebras inside BL-algebras: idempotent monoid multiplication `x * x = x`. -/
def IsGodelBL (L : Type*) [HajekBLAlgebra L] : Prop := ∀ x : L, x * x = x

/-- Product algebras inside BL-algebras: `¬a ⊔ ((a ⇨ a * b) ⇨ b) = ⊤`. -/
def IsProductBL (L : Type*) [HajekBLAlgebra L] : Prop :=
  ∀ a b : L, HajekBLAlgebra.neg a ⊔ ((a ⇨ (a * b)) ⇨ b) = ⊤

theorem IsMVBL.of_equiv {L M : Type*} [HajekBLAlgebra L] [HajekBLAlgebra M]
    (e : HajekBLEquiv L M) (h : IsMVBL L) : IsMVBL M := fun y ↦ by
  obtain ⟨x, rfl⟩ := e.surjective y
  simpa only [← e.toHajekBLHom_apply, e.toHajekBLHom.map_neg] using congrArg e (h x)

theorem IsGodelBL.of_equiv {L M : Type*} [HajekBLAlgebra L] [HajekBLAlgebra M]
    (e : HajekBLEquiv L M) (h : IsGodelBL L) : IsGodelBL M := fun y ↦ by
  obtain ⟨x, rfl⟩ := e.surjective y
  simpa only [← e.toHajekBLHom_apply, e.toHajekBLHom.map_mul] using congrArg e (h x)

theorem IsProductBL.of_equiv {L M : Type*} [HajekBLAlgebra L] [HajekBLAlgebra M]
    (e : HajekBLEquiv L M) (h : IsProductBL L) : IsProductBL M := fun a b ↦ by
  obtain ⟨x, rfl⟩ := e.surjective a; obtain ⟨y, rfl⟩ := e.surjective b
  simpa only [← e.toHajekBLHom_apply, e.toHajekBLHom.map_sup, e.toHajekBLHom.map_neg,
    e.toHajekBLHom.map_himp, e.toHajekBLHom.map_mul, e.toHajekBLHom.map_top] using
    congrArg e (h x y)

private theorem mvAlgebra_mvSub_eq_mvNeg_mvImp {A : Type*} [MVAlgebra A] (x y : A) :
    MVAlgebra.mvSub x y = MVAlgebra.mvNeg (MVAlgebra.mvImp x y) := by
  rw [MVAlgebra.mvSub_def, MVAlgebra.mvMul_def, MVAlgebra.mvNeg_neg, MVAlgebra.mvImp_def]

open MVAlgebra in
private theorem mvAlgebra_himp_sup_himp {A : Type*} [MVAlgebra A] (x y : A) :
    mvSup (mvImp x y) (mvImp y x) = mvOne := by
  let a := toAsResiduatedLattice (A := A)
  let m : A := ofAsResiduatedLattice (a x ⊓ a y)
  let z : A := mvInf (mvSub x y) (mvSub y x)
  have hm_eq : ∀ u v : A, mvImp u (ofAsResiduatedLattice (a u ⊓ a v)) = mvImp u v := fun u v ↦ by
    have h := ResiduatedLattice.ldiv_inf (A := AsResiduatedLattice A) (a u) (a u) (a v)
    simp only [CommResiduatedLattice.ldiv_eq_himp] at h
    have h1 : (1 : AsResiduatedLattice A) = ⊤ := ofAsResiduatedLattice.injective
      (by rw [ofAsResiduatedLattice_one, ofAsResiduatedLattice_top])
    rw [show a u ⇨ a u = ⊤ from le_antisymm le_top (h1 ▸ CommResiduatedLattice.himp_self_ge_one _),
      top_inf_eq] at h
    simpa [a, ofAsResiduatedLattice_himp] using congrArg ofAsResiduatedLattice h
  have hsub_xm : mvSub x m = mvSub x y := by
    rw [mvAlgebra_mvSub_eq_mvNeg_mvImp, mvAlgebra_mvSub_eq_mvNeg_mvImp, hm_eq x y]
  have hsub_ym : mvSub y m = mvSub y x := by
    rw [mvAlgebra_mvSub_eq_mvNeg_mvImp, mvAlgebra_mvSub_eq_mvNeg_mvImp,
      show m = ofAsResiduatedLattice (a y ⊓ a x) from
        congrArg ofAsResiduatedLattice (inf_comm _ _),
      hm_eq y x]
  have hzm : mvLe z (mvNeg m) := mvLe_trans (mvInf_le_left (mvSub x y) (mvSub y x)) <| by
    rw [← hsub_xm, mvSub_def, mvMul_comm]
    simpa [mvMul_one] using mvMul_mono (mvLe_refl (mvNeg m)) (mvLe_one x)
  have hm_le : mvLe m x ∧ mvLe m y := by
    rw [← toAsResiduatedLattice_le_iff, ← toAsResiduatedLattice_le_iff,
      toAsResiduatedLattice_ofAsResiduatedLattice]; exact ⟨inf_le_left, inf_le_right⟩
  have hadd_le : ∀ w : A, mvLe m w → mvLe z (mvSub w m) → mvLe (mvAdd m z) w := fun w hmw hzw ↦ by
    have h1 := mvAdd_mono (mvLe_refl m) hzw
    rw [mvAdd_comm m (mvSub w m), mvAlgebra_mvSub_eq_mvNeg_mvImp, mvImp_def, ← mvSup_def] at h1
    exact mvLe_trans h1 (mvSup_le (mvLe_refl w) hmw)
  have hadd_m : mvLe (mvAdd m z) m := by
    have hx := hadd_le x hm_le.1 (hsub_xm ▸ mvInf_le_left (mvSub x y) (mvSub y x))
    have hy := hadd_le y hm_le.2 (hsub_ym ▸ mvInf_le_right (mvSub x y) (mvSub y x))
    rw [← toAsResiduatedLattice_le_iff] at hx hy ⊢
    simpa [m, a, toAsResiduatedLattice_mvInf] using le_inf hx hy
  have hsub_add : mvSub (mvAdd z m) m = mvZero := by
    rw [mvAdd_comm]
    have h1 := mvMul_mono hadd_m (mvLe_refl (mvNeg m))
    rw [← mvSub_def, ← mvSub_def, mvSub_self] at h1
    exact mvLe_antisymm h1 (zero_mvLe _)
  have hz_eq : z = mvZero := by
    have hsup := mvSup_comm (mvNeg z) (mvNeg (mvNeg m)) ▸
      mvSup_eq_right_of_mvLe (mvNeg_mvLe_mvNeg_iff.mpr hzm)
    have hsub_eq : mvSub (mvAdd z m) m = mvInf z (mvNeg m) := by
      rw [mvAlgebra_mvSub_eq_mvNeg_mvImp, mvImp_def, mvInf_def, mvNeg_neg, mvSup_def, mvNeg_neg]
    rw [← (show mvInf z (mvNeg m) = z by rw [mvInf_def, hsup, mvNeg_neg]), ← hsub_eq, hsub_add]
  have hneg_z : mvNeg z = mvOne := by rw [hz_eq, ← mvNeg_neg (mvOne : A), mvNeg_one]
  simpa [z, mvInf_def, mvNeg_neg, mvAlgebra_mvSub_eq_mvNeg_mvImp] using hneg_z

/-- Every `MVAlgebra` wrapped in `MVAlgebra.AsResiduatedLattice` is a `HajekBLAlgebra`. -/
@[instance_reducible]
def mvAlgebraAsHajekBL (A : Type*) [MVAlgebra A] :
    HajekBLAlgebra (MVAlgebra.AsResiduatedLattice A) :=
  { one_eq_top := MVAlgebra.ofAsResiduatedLattice.injective
      (by rw [MVAlgebra.ofAsResiduatedLattice_one, MVAlgebra.ofAsResiduatedLattice_top]),
    inf_eq_mul_himp := fun a b ↦ MVAlgebra.ofAsResiduatedLattice.injective (by
      rw [MVAlgebra.ofAsResiduatedLattice_inf, MVAlgebra.ofAsResiduatedLattice_mul,
        MVAlgebra.ofAsResiduatedLattice_himp]; exact MVAlgebra.mvInf_eq_mvMul_mvImp _ _),
    himp_sup_himp := fun a b ↦ MVAlgebra.ofAsResiduatedLattice.injective (by
      rw [MVAlgebra.ofAsResiduatedLattice_sup, MVAlgebra.ofAsResiduatedLattice_himp,
        MVAlgebra.ofAsResiduatedLattice_himp, MVAlgebra.ofAsResiduatedLattice_top]
      exact mvAlgebra_himp_sup_himp _ _) }

theorem isMVBL_asResiduatedLattice (A : Type*) [MVAlgebra A] :
    @IsMVBL _ (mvAlgebraAsHajekBL A) := by
  let _ := mvAlgebraAsHajekBL A
  intro x; apply MVAlgebra.ofAsResiduatedLattice.injective
  simp only [HajekBLAlgebra.neg_apply, MVAlgebra.ofAsResiduatedLattice_himp,
    MVAlgebra.ofAsResiduatedLattice_bot, MVAlgebra.mvImp_zero, MVAlgebra.mvNeg_neg]

/-- Every involutive BL-algebra (`IsMVBL`) induces an `MVAlgebra` via `x ⊕ y := ¬(¬x * ¬y)`. -/
@[instance_reducible]
def toMVAlgebra {L : Type*} [HajekBLAlgebra L] (hMV : IsMVBL L) : MVAlgebra L :=
  { mvAdd := fun x y ↦ HajekBLAlgebra.neg (HajekBLAlgebra.neg x * HajekBLAlgebra.neg y),
    mvNeg := HajekBLAlgebra.neg, mvZero := ⊥,
    mvAdd_assoc := fun x y z ↦ congrArg HajekBLAlgebra.neg (by rw [hMV, hMV, mul_assoc]),
    mvAdd_comm := fun x y ↦ congrArg HajekBLAlgebra.neg (mul_comm _ _),
    mvAdd_zero := fun x ↦ by rw [HajekBLAlgebra.neg_bot, ← HajekBLAlgebra.one_eq_top, mul_one, hMV],
    mvNeg_neg := hMV,
    mvAdd_neg_zero := fun x ↦ by
      rw [HajekBLAlgebra.neg_bot, HajekBLAlgebra.neg_top, HajekBLAlgebra.mul_bot,
        HajekBLAlgebra.neg_bot],
    lukasiewicz := fun x y ↦ by
      have himp_eq : ∀ a b : L, a ⇨ b = HajekBLAlgebra.neg (a * HajekBLAlgebra.neg b) := fun a b ↦
        le_antisymm
          (by rw [HajekBLAlgebra.neg_apply, HajekBLAlgebra.le_himp_iff]
              calc (a * HajekBLAlgebra.neg b) * (a ⇨ b) = (a * (a ⇨ b)) * HajekBLAlgebra.neg b :=
                    by ac_rfl
                _ ≤ b * HajekBLAlgebra.neg b :=
                    ResiduatedLattice.mul_mono (CommResiduatedLattice.mul_himp_le _ _) le_rfl
                _ ≤ ⊥ := CommResiduatedLattice.mul_himp_le b ⊥)
          (by have h1 : HajekBLAlgebra.neg (a * HajekBLAlgebra.neg b) * a ≤
                  HajekBLAlgebra.neg (HajekBLAlgebra.neg b) := by
                rw [HajekBLAlgebra.neg_apply (HajekBLAlgebra.neg b), HajekBLAlgebra.le_himp_iff]
                calc HajekBLAlgebra.neg b * (HajekBLAlgebra.neg (a * HajekBLAlgebra.neg b) * a) =
                      (a * HajekBLAlgebra.neg b) * HajekBLAlgebra.neg (a * HajekBLAlgebra.neg b) :=
                        by ac_rfl
                  _ ≤ ⊥ := CommResiduatedLattice.mul_himp_le _ _
              rw [hMV b, mul_comm] at h1; exact HajekBLAlgebra.le_himp_iff.mpr h1)
      have hcontra : ∀ a b : L, a ⇨ b = HajekBLAlgebra.neg b ⇨ HajekBLAlgebra.neg a := fun a b ↦ by
        rw [himp_eq a b, himp_eq (HajekBLAlgebra.neg b) (HajekBLAlgebra.neg a), hMV a, mul_comm]
      have hstep : ∀ u v : L,
          HajekBLAlgebra.neg (HajekBLAlgebra.neg (HajekBLAlgebra.neg (HajekBLAlgebra.neg
            (HajekBLAlgebra.neg (HajekBLAlgebra.neg u) * HajekBLAlgebra.neg v))) *
              HajekBLAlgebra.neg v) =
            HajekBLAlgebra.neg (HajekBLAlgebra.neg u ⊓ HajekBLAlgebra.neg v) := fun u v ↦ by
        rw [hMV u, ← himp_eq u v, hMV (u ⇨ v), hcontra u v, mul_comm,
          ← HajekBLAlgebra.inf_eq_mul_himp, inf_comm]
      exact (hstep x y).trans
        ((congrArg HajekBLAlgebra.neg (inf_comm _ _)).trans (hstep y x).symm) }

theorem isGodelBL_iff_mul_eq_inf {L : Type*} [HajekBLAlgebra L] :
    IsGodelBL L ↔ ∀ a b : L, a * b = a ⊓ b :=
  ⟨fun hG a b ↦ le_antisymm (HajekBLAlgebra.mul_le_inf a b)
      ((hG (a ⊓ b)).symm ▸ ResiduatedLattice.mul_mono inf_le_left inf_le_right),
    fun h a ↦ by rw [h a a, inf_idem]⟩

/-- Every idempotent BL-algebra (`IsGodelBL`) is a `HeytingAlgebra` with `aᶜ := ¬a`. -/
@[instance_reducible]
def toHeytingAlgebra {L : Type*} [HajekBLAlgebra L] (hG : IsGodelBL L) : HeytingAlgebra L :=
  let _ : Compl L := ⟨HajekBLAlgebra.neg⟩
  let _ : GeneralizedHeytingAlgebra L :=
    { le_himp_iff := fun a b c ↦ by
        rw [← (isGodelBL_iff_mul_eq_inf.mp hG) a b, mul_comm, HajekBLAlgebra.le_himp_iff] }
  { himp_bot := fun _ ↦ rfl }

/-- Every prelinear `HeytingAlgebra` is a Godel `HajekBLAlgebra` with `a * b := a ⊓ b`. -/
@[instance_reducible]
def heytingToHajekBLAlgebra (H : Type*) [HeytingAlgebra H]
    (hpre : ∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤) : HajekBLAlgebra H :=
  { mul := (· ⊓ ·), mul_assoc := inf_assoc, one := ⊤, one_mul := top_inf_eq,
    mul_one := inf_top_eq, mul_comm := inf_comm, npow := @npowRec H ⟨⊤⟩ ⟨(· ⊓ ·)⟩,
    mul_le_iff_le_himp := fun {x y z} ↦ by
      change x ⊓ y ≤ z ↔ y ≤ x ⇨ z; rw [inf_comm, ← le_himp_iff],
    one_eq_top := rfl, himp_sup_himp := hpre,
    inf_eq_mul_himp := fun a b ↦ by
      change a ⊓ b = a ⊓ (a ⇨ b)
      exact le_antisymm (le_inf inf_le_left (le_himp_iff.mpr (inf_le_left.trans inf_le_right)))
        (le_inf inf_le_left (by rw [inf_comm]; exact himp_inf_le)) }

theorem isGodelBL_heytingToHajekBLAlgebra (H : Type*) [HeytingAlgebra H]
    (hpre : ∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤) :
    @IsGodelBL H (heytingToHajekBLAlgebra H hpre) := fun a ↦ by
  change a ⊓ a = a; exact inf_idem a

theorem isProductBL_chain_cancellative {L : Type*} [HajekBLAlgebra L]
    (htot : Std.Total (α := L) (· ≤ ·)) (hP : IsProductBL L)
    {a b c : L} (ha : a ≠ ⊥) (habc : a * b = a * c) : b = c := by
  have hneg : HajekBLAlgebra.neg a ≠ ⊤ := fun htop ↦ ha (le_bot_iff.mp (by
    have h := HajekBLAlgebra.le_neg_neg a; rwa [htop, HajekBLAlgebra.neg_top] at h))
  have hcancel : ∀ x y : L, a * x = a * y → x ≤ y := fun x y hxy ↦ by
    have hsup := hP a y
    rcases htot.total (HajekBLAlgebra.neg a) ((a ⇨ (a * y)) ⇨ y) with h1 | h1
    · rw [sup_eq_right.mpr h1, HajekBLAlgebra.himp_eq_top_iff] at hsup
      exact (HajekBLAlgebra.le_himp_iff.mpr (hxy ▸ le_rfl)).trans hsup
    · exact False.elim (hneg (by rwa [sup_eq_left.mpr h1] at hsup))
  exact le_antisymm (hcancel b c habc) (hcancel c b habc.symm)

/-! ### Continuous T-Norm Algebras on `[0, 1]` -/

/-- Wrapper around `unitInterval` carrying the residuated BL-algebra structure induced by a
continuous t-norm `T`. -/
structure TNormAlg (T : TNorm) where
  /-- Underlying element in `[0, 1]`. -/
  val : unitInterval

@[ext] theorem TNormAlg.ext {T : TNorm} {x y : TNormAlg T} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable instance (T : TNorm) : LinearOrder (TNormAlg T) :=
  { le x y := x.val ≤ y.val, lt x y := x.val < y.val, le_refl _ := le_rfl,
    le_trans _ _ _ := le_trans, lt_iff_le_not_ge _ _ := lt_iff_le_not_ge,
    le_antisymm _ _ h1 h2 := TNormAlg.ext (le_antisymm h1 h2),
    le_total x y := le_total x.val y.val, toDecidableLE := Classical.decRel _ }

instance (T : TNorm) : BoundedOrder (TNormAlg T) :=
  { top := ⟨1⟩, bot := ⟨0⟩, le_top x := x.val.2.2, bot_le x := x.val.2.1 }

instance (T : TNorm) : Nontrivial (TNormAlg T) :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg (fun z : TNormAlg T ↦ (z.val : ℝ)) h)⟩

@[simp] theorem TNormAlg.le_iff {T : TNorm} {x y : TNormAlg T} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[simp] theorem TNormAlg.lt_iff {T : TNorm} {x y : TNormAlg T} : x < y ↔ x.val < y.val := Iff.rfl

private theorem tnormAlg_inf_val {T : TNorm} (a b : TNormAlg T) :
    (a ⊓ b).val = min a.val b.val := by
  rcases le_total a.val b.val with h | h <;> simp [TNormAlg.le_iff.mpr h, h]

private theorem tnormAlg_sup_val {T : TNorm} (a b : TNormAlg T) :
    (a ⊔ b).val = max a.val b.val := by
  rcases le_total a.val b.val with h | h <;> simp [TNormAlg.le_iff.mpr h, h]

/-- Every continuous t-norm `T` induces a `HajekBLAlgebra` structure on `TNormAlg T`. -/
@[instance_reducible]
noncomputable def continuousTNormHajekBLAlgebra (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) :
    HajekBLAlgebra (TNormAlg T) :=
  { mul x y := ⟨T x.val y.val⟩, mul_assoc x y z := TNormAlg.ext (T.assoc x.val y.val z.val),
    one := ⟨1⟩, one_mul x := TNormAlg.ext (T.one_left x.val),
    mul_one x := TNormAlg.ext (T.one_right x.val),
    mul_comm x y := TNormAlg.ext (T.comm x.val y.val),
    npow := @npowRec (TNormAlg T) ⟨⟨1⟩⟩ ⟨fun x y ↦ ⟨T x.val y.val⟩⟩,
    himp x y := ⟨T.resid x.val y.val⟩,
    mul_le_iff_le_himp {x y z} := by
      change T x.val y.val ≤ z.val ↔ y.val ≤ T.resid x.val z.val
      rw [T.comm x.val y.val]; exact (TNorm.le_resid_iff T hT x.val z.val y.val).symm,
    one_eq_top := rfl,
    inf_eq_mul_himp a b := TNormAlg.ext (by
      change (a ⊓ b).val = T a.val (T.resid a.val b.val)
      rw [tnormAlg_inf_val]; exact TNorm.min_eq_mul_resid T hT a.val b.val),
    himp_sup_himp a b := TNormAlg.ext (by
      change ((⟨T.resid a.val b.val⟩ : TNormAlg T) ⊔ ⟨T.resid b.val a.val⟩).val = 1
      rw [tnormAlg_sup_val]; exact TNorm.resid_max_resid T hT a.val b.val) }

noncomputable instance instHajekBLAlgebraLukasiewicz :
    HajekBLAlgebra (TNormAlg TNorm.lukasiewicz) :=
  continuousTNormHajekBLAlgebra TNorm.lukasiewicz TNorm.continuous_lukasiewicz

noncomputable instance instHajekBLAlgebraGodel : HajekBLAlgebra (TNormAlg TNorm.godel) :=
  continuousTNormHajekBLAlgebra TNorm.godel TNorm.continuous_godel

noncomputable instance instHajekBLAlgebraProduct : HajekBLAlgebra (TNormAlg TNorm.product) :=
  continuousTNormHajekBLAlgebra TNorm.product TNorm.continuous_product

theorem isMVBL_lukasiewicz : IsMVBL (TNormAlg TNorm.lukasiewicz) := fun x ↦ by
  apply TNormAlg.ext; apply Subtype.ext
  change ((TNorm.lukasiewicz.resid (TNorm.lukasiewicz.resid x.val 0) 0 : unitInterval) : ℝ) = x.val
  rw [TNorm.resid_lukasiewicz, coe_lukasiewiczImplication, coe_lukasiewiczImplication]
  simp only [Set.Icc.coe_zero, add_zero]
  have hm1 : min (1 : ℝ) (1 - (x.val : ℝ)) = 1 - x.val := min_eq_right (by linarith [x.val.2.1])
  rw [hm1, show 1 - (1 - (x.val : ℝ)) = x.val by ring, min_eq_right x.val.2.2]

theorem isGodelBL_godel : IsGodelBL (TNormAlg TNorm.godel) := fun x ↦
  TNormAlg.ext (by change TNorm.godel x.val x.val = x.val; rw [TNorm.godel_apply, min_self])

theorem isProductBL_product : IsProductBL (TNormAlg TNorm.product) := fun a b ↦ by
  by_cases ha : a.val = 0
  · have hneg : HajekBLAlgebra.neg a = ⊤ := TNormAlg.ext (by
      change TNorm.product.resid a.val 0 = 1
      rw [ha, TNorm.resid_product, goguenImplication_zero_left])
    rw [hneg]; exact top_sup_eq _
  · have ha_pos : 0 < a.val := lt_of_le_of_ne a.val.2.1 (Ne.symm ha)
    have himp : a ⇨ (a * b) = b := TNormAlg.ext (Subtype.ext (by
      change (TNorm.product.resid a.val (TNorm.product a.val b.val) : ℝ) = b.val
      rw [TNorm.resid_product, coe_goguenImplication_of_pos ha_pos, TNorm.product_apply,
        Set.Icc.coe_mul, mul_div_cancel_left₀ _ (ne_of_gt (Subtype.coe_lt_coe.mpr ha_pos)),
        min_eq_left b.val.2.2]))
    rw [himp, HajekBLAlgebra.himp_self]; exact sup_top_eq _

private theorem half_val_pos : (0 : ℝ) < halfUnitInterval := by rw [coe_halfUnitInterval]; norm_num

private theorem godel_neg_half :
    HajekBLAlgebra.neg (⟨halfUnitInterval⟩ : TNormAlg TNorm.godel) = ⊥ :=
  TNormAlg.ext (by
    change TNorm.godel.resid halfUnitInterval 0 = 0; rw [TNorm.resid_godel, godelImplication_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.coe_le_coe.mpr h) (not_le.mpr half_val_pos))

private theorem tnormAlg_val_coe_eq {T : TNorm} {x y : TNormAlg T} (h : x = y) :
    (x.val : ℝ) = y.val := congrArg (fun z ↦ (z.val : ℝ)) h

theorem not_isGodelBL_lukasiewicz : ¬ IsGodelBL (TNormAlg TNorm.lukasiewicz) := fun h ↦ by
  have hh := tnormAlg_val_coe_eq (h ⟨halfUnitInterval⟩)
  change (TNorm.lukasiewicz halfUnitInterval halfUnitInterval : ℝ) = halfUnitInterval at hh
  rw [TNorm.coe_lukasiewicz, coe_halfUnitInterval] at hh; norm_num at hh

theorem not_isProductBL_lukasiewicz : ¬ IsProductBL (TNormAlg TNorm.lukasiewicz) := fun h ↦ by
  let x : TNormAlg TNorm.lukasiewicz := ⟨halfUnitInterval⟩
  let y : TNormAlg TNorm.lukasiewicz := ⟨quarterUnitInterval⟩
  have hh := tnormAlg_val_coe_eq (h x y)
  have h1 : HajekBLAlgebra.neg x = x := TNormAlg.ext (Subtype.ext (by
    change (TNorm.lukasiewicz.resid halfUnitInterval 0 : ℝ) = halfUnitInterval
    rw [TNorm.resid_lukasiewicz, coe_lukasiewiczImplication, coe_halfUnitInterval]; norm_num))
  have hmul : x * y = ⊥ := TNormAlg.ext (Subtype.ext (by
    change (TNorm.lukasiewicz halfUnitInterval quarterUnitInterval : ℝ) = 0
    rw [TNorm.coe_lukasiewicz, coe_halfUnitInterval, coe_quarterUnitInterval]; norm_num))
  have h4 : ((x ⇨ (x * y)) ⇨ y) = ⟨threeQuartersUnitInterval⟩ := TNormAlg.ext (Subtype.ext (by
    rw [hmul, ← HajekBLAlgebra.neg_apply, h1]
    change (TNorm.lukasiewicz.resid halfUnitInterval quarterUnitInterval : ℝ) =
      threeQuartersUnitInterval
    rw [TNorm.resid_lukasiewicz, coe_lukasiewiczImplication, coe_halfUnitInterval,
      coe_quarterUnitInterval, coe_threeQuartersUnitInterval]; norm_num))
  rw [h1, h4, sup_eq_right.mpr (show x ≤ ⟨threeQuartersUnitInterval⟩ from by
    change (halfUnitInterval : ℝ) ≤ threeQuartersUnitInterval
    rw [coe_halfUnitInterval, coe_threeQuartersUnitInterval]; norm_num)] at hh
  change (threeQuartersUnitInterval : ℝ) = 1 at hh
  rw [coe_threeQuartersUnitInterval] at hh; norm_num at hh

theorem not_isMVBL_godel : ¬ IsMVBL (TNormAlg TNorm.godel) := fun h ↦ by
  have hh := tnormAlg_val_coe_eq (h ⟨halfUnitInterval⟩)
  rw [godel_neg_half, HajekBLAlgebra.neg_bot] at hh
  change (1 : ℝ) = halfUnitInterval at hh; rw [coe_halfUnitInterval] at hh; norm_num at hh

theorem not_isProductBL_godel : ¬ IsProductBL (TNormAlg TNorm.godel) := fun h ↦ by
  let x : TNormAlg TNorm.godel := ⟨halfUnitInterval⟩
  let y : TNormAlg TNorm.godel := ⟨threeQuartersUnitInterval⟩
  have hh := tnormAlg_val_coe_eq (h x y)
  have hmul : x * y = x := TNormAlg.ext (by
    change TNorm.godel halfUnitInterval threeQuartersUnitInterval = halfUnitInterval
    rw [TNorm.godel_apply, min_eq_left]; change (halfUnitInterval : ℝ) ≤ threeQuartersUnitInterval
    rw [coe_halfUnitInterval, coe_threeQuartersUnitInterval]; norm_num)
  rw [hmul, HajekBLAlgebra.himp_self, HajekBLAlgebra.top_himp, godel_neg_half, bot_sup_eq] at hh
  change (threeQuartersUnitInterval : ℝ) = 1 at hh
  rw [coe_threeQuartersUnitInterval] at hh; norm_num at hh

theorem not_isMVBL_product : ¬ IsMVBL (TNormAlg TNorm.product) := fun h ↦ by
  have hh := tnormAlg_val_coe_eq (h ⟨halfUnitInterval⟩)
  have hneg : HajekBLAlgebra.neg (⟨halfUnitInterval⟩ : TNormAlg TNorm.product) = ⊥ :=
    TNormAlg.ext (Subtype.ext (by
      change (TNorm.product.resid halfUnitInterval 0 : ℝ) = 0
      rw [TNorm.resid_product, coe_goguenImplication_of_pos (Subtype.coe_lt_coe.mp half_val_pos)]
      simp))
  rw [hneg, HajekBLAlgebra.neg_bot] at hh
  change (1 : ℝ) = halfUnitInterval at hh; rw [coe_halfUnitInterval] at hh; norm_num at hh

theorem not_isGodelBL_product : ¬ IsGodelBL (TNormAlg TNorm.product) := fun h ↦ by
  have hh := tnormAlg_val_coe_eq (h ⟨halfUnitInterval⟩)
  change (TNorm.product halfUnitInterval halfUnitInterval : ℝ) = halfUnitInterval at hh
  rw [TNorm.coe_product, coe_halfUnitInterval] at hh; norm_num at hh

theorem isEmpty_hajekBLEquiv_lukasiewicz_godel :
    IsEmpty (HajekBLEquiv (TNormAlg TNorm.lukasiewicz) (TNormAlg TNorm.godel)) :=
  ⟨fun e ↦ not_isMVBL_godel (isMVBL_lukasiewicz.of_equiv e)⟩

theorem isEmpty_hajekBLEquiv_lukasiewicz_product :
    IsEmpty (HajekBLEquiv (TNormAlg TNorm.lukasiewicz) (TNormAlg TNorm.product)) :=
  ⟨fun e ↦ not_isMVBL_product (isMVBL_lukasiewicz.of_equiv e)⟩

theorem isEmpty_hajekBLEquiv_godel_product :
    IsEmpty (HajekBLEquiv (TNormAlg TNorm.godel) (TNormAlg TNorm.product)) :=
  ⟨fun e ↦ not_isGodelBL_product (isGodelBL_godel.of_equiv e)⟩

/-! ## Section 2: Prime Deductive Filters and Birkhoff-Hajek Subdirect Representation -/

theorem toCon_r_iff_himp {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) {x y : L} :
    F.toCon.toSetoid x y ↔ (x ⇨ y) ∈ F ∧ (y ⇨ x) ∈ F := by
  rw [NormalDeductiveFilter.toCon_r_iff_biresid_mem, ResiduatedLattice.biresid_def,
    CommResiduatedLattice.ldiv_eq_himp, CommResiduatedLattice.ldiv_eq_himp]
  exact ⟨fun h ↦ ⟨F.mem_of_le h inf_le_left, F.mem_of_le h inf_le_right⟩,
    fun ⟨h1, h2⟩ ↦ F.inf_mem h1 h2⟩

theorem filter_himp_trans_mem {L : Type*} [HajekBLAlgebra L] (F : NormalDeductiveFilter L)
    {x y z : L} (hxy : x ⇨ y ∈ F) (hyz : y ⇨ z ∈ F) : x ⇨ z ∈ F :=
  F.mem_of_le (F.mul_mem hxy hyz) (by
    simpa [CommResiduatedLattice.ldiv_eq_himp] using
      (ResiduatedLattice.ldiv_mul_ldiv_le (A := L) x y z))

theorem filter_himp_well_defined {L : Type*} [HajekBLAlgebra L] (F : NormalDeductiveFilter L)
    {x₁ x₂ y₁ y₂ : L} (hx : F.toCon.toSetoid x₁ x₂) (hy : F.toCon.toSetoid y₁ y₂) :
    (x₁ ⇨ y₁ ∈ F) = (x₂ ⇨ y₂ ∈ F) := by
  change F.toCon.toSetoid _ _ at hx; change F.toCon.toSetoid _ _ at hy
  rw [toCon_r_iff_himp] at hx hy
  exact propext ⟨fun h ↦ filter_himp_trans_mem F hx.2 (filter_himp_trans_mem F h hy.1),
    fun h ↦ filter_himp_trans_mem F hx.1 (filter_himp_trans_mem F h hy.2)⟩

/-- Quotient of a BL-algebra by the congruence `F.toCon` of a `NormalDeductiveFilter F`. -/
@[expose] def FilterQuotient {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) : Type _ :=
  Quotient F.toCon.toSetoid

/-- Canonical quotient map `L → FilterQuotient F`. -/
@[expose] def filterQuotientMkFun {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) (x : L) : FilterQuotient F :=
  Quotient.mk F.toCon.toSetoid x

theorem filter_himp_mem_of_le {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) {a b : L} (h : a ≤ b) : a ⇨ b ∈ F := by
  rw [HajekBLAlgebra.himp_eq_top_iff.mpr h, ← HajekBLAlgebra.one_eq_top]; exact F.one_mem

instance instHajekBLAlgebraFilterQuotient {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) : HajekBLAlgebra (FilterQuotient F) :=
  let leq : FilterQuotient F → FilterQuotient F → Prop :=
    Quotient.lift₂ (fun x y ↦ x ⇨ y ∈ F) (fun _ _ _ _ ↦ filter_himp_well_defined F)
  { le := leq
    lt := fun a b ↦ leq a b ∧ ¬ leq b a
    le_refl := fun x ↦ Quotient.inductionOn x fun _ ↦ filter_himp_mem_of_le F le_rfl
    le_trans := fun x y z ↦ Quotient.inductionOn₃ x y z fun _ _ _ ↦ filter_himp_trans_mem F
    lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
    le_antisymm := fun x y ↦ Quotient.inductionOn₂ x y fun _ _ h1 h2 ↦
      Quotient.sound ((toCon_r_iff_himp F).mpr ⟨h1, h2⟩)
    sup := Quotient.map₂ (· ⊔ ·) (fun _ _ hx _ _ hy ↦ F.toCon.sup hx hy)
    inf := Quotient.map₂ (· ⊓ ·) (fun _ _ hx _ _ hy ↦ F.toCon.inf hx hy)
    le_sup_left := fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦ filter_himp_mem_of_le F le_sup_left
    le_sup_right := fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦
      filter_himp_mem_of_le F le_sup_right
    sup_le := fun x y z ↦ Quotient.inductionOn₃ x y z fun _ _ _ h1 h2 ↦ by
      change (_ ⊔ _) ⇨ _ ∈ F; rw [HajekBLAlgebra.sup_himp]; exact F.inf_mem h1 h2
    inf_le_left := fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦ filter_himp_mem_of_le F inf_le_left
    inf_le_right := fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦
      filter_himp_mem_of_le F inf_le_right
    le_inf := fun a b c ↦ Quotient.inductionOn₃ a b c fun _ _ _ h1 h2 ↦ by
      change _ ⇨ (_ ⊓ _) ∈ F; rw [HajekBLAlgebra.himp_inf]; exact F.inf_mem h1 h2
    top := filterQuotientMkFun F ⊤, bot := filterQuotientMkFun F ⊥
    le_top := fun x ↦ Quotient.inductionOn x fun _ ↦ filter_himp_mem_of_le F le_top
    bot_le := fun x ↦ Quotient.inductionOn x fun _ ↦ filter_himp_mem_of_le F bot_le
    mul := Quotient.map₂ (· * ·) (fun _ _ hx _ _ hy ↦ F.toCon.mul hx hy)
    mul_assoc := fun x y z ↦ Quotient.inductionOn₃ x y z fun a b c ↦
      congrArg (filterQuotientMkFun F) (mul_assoc a b c)
    one := filterQuotientMkFun F 1
    one_mul := fun x ↦ Quotient.inductionOn x fun a ↦
      congrArg (filterQuotientMkFun F) (one_mul a)
    mul_one := fun x ↦ Quotient.inductionOn x fun a ↦
      congrArg (filterQuotientMkFun F) (mul_one a)
    mul_comm := fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦
      congrArg (filterQuotientMkFun F) (mul_comm a b)
    npow := @npowRec (FilterQuotient F) ⟨filterQuotientMkFun F 1⟩
      ⟨Quotient.map₂ (· * ·) (fun _ _ hx _ _ hy ↦ F.toCon.mul hx hy)⟩
    himp := Quotient.map₂ (· ⇨ ·) (fun _ _ hx _ _ hy ↦ by
      simpa only [← CommResiduatedLattice.ldiv_eq_himp] using F.toCon.ldiv hx hy)
    mul_le_iff_le_himp := fun {x y z} ↦ Quotient.inductionOn₃ x y z fun a b c ↦ by
      change (a * b) ⇨ c ∈ F ↔ b ⇨ (a ⇨ c) ∈ F
      rw [← HajekBLAlgebra.himp_himp_eq_mul_himp, HajekBLAlgebra.himp_himp_comm]
    one_eq_top := congrArg (filterQuotientMkFun F) (HajekBLAlgebra.one_eq_top (L := L))
    inf_eq_mul_himp := fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦
      congrArg (filterQuotientMkFun F) (HajekBLAlgebra.inf_eq_mul_himp x y)
    himp_sup_himp := fun a b ↦ Quotient.inductionOn₂ a b fun x y ↦
      congrArg (filterQuotientMkFun F) (HajekBLAlgebra.himp_sup_himp x y) }

/-- Quotient homomorphism `L → FilterQuotient F`. -/
@[expose] def filterQuotientMk {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) : HajekBLHom L (FilterQuotient F) :=
  { toFun := filterQuotientMkFun F, map_bot' := rfl, map_top' := rfl,
    map_inf' _ _ := rfl, map_sup' _ _ := rfl, map_mul' _ _ := rfl, map_himp' _ _ := rfl }

theorem filterQuotientMk_surjective {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) : Function.Surjective (filterQuotientMk F) :=
  fun q ↦ Quotient.exists_rep q

@[simp] theorem filterQuotientMk_le_iff {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) {x y : L} :
    filterQuotientMk F x ≤ filterQuotientMk F y ↔ x ⇨ y ∈ F := Iff.rfl

theorem filterQuotientMk_eq_top_iff {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) {x : L} :
    filterQuotientMk F x = ⊤ ↔ x ∈ F := by
  change Quotient.mk F.toCon.toSetoid x = Quotient.mk F.toCon.toSetoid ⊤ ↔ x ∈ F
  rw [Quotient.eq, toCon_r_iff_himp]
  simp only [HajekBLAlgebra.himp_top, HajekBLAlgebra.top_himp]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨HajekBLAlgebra.one_eq_top (L := L) ▸ F.one_mem, h⟩⟩

theorem nontrivial_filterQuotient_iff {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) : Nontrivial (FilterQuotient F) ↔ F ≠ ⊤ := by
  constructor
  · intro ⟨⟨q₁, q₂, hne⟩⟩ htop
    obtain ⟨x, rfl⟩ := filterQuotientMk_surjective F q₁
    obtain ⟨y, rfl⟩ := filterQuotientMk_surjective F q₂
    apply hne; refine Quotient.sound ?_
    change F.toCon.toSetoid x y; rw [toCon_r_iff_himp, htop]; simp [NormalDeductiveFilter.mem_top]
  · intro hne
    refine ⟨⟨⊥, ⊤, fun heq ↦ hne (NormalDeductiveFilter.ext fun x ↦
      ⟨fun _ ↦ NormalDeductiveFilter.mem_top x, fun _ ↦
        F.mem_of_le ((filterQuotientMk_eq_top_iff (F := F) (x := ⊥)).mp heq) bot_le⟩)⟩⟩

/-- A normal deductive filter `F` is prime if it is proper (`F ≠ ⊤`) and join-prime. -/
def IsPrimeFilter {L : Type*} [HajekBLAlgebra L] (F : NormalDeductiveFilter L) : Prop :=
  F ≠ ⊤ ∧ ∀ a b : L, a ⊔ b ∈ F → a ∈ F ∨ b ∈ F

/-- Characterization of prime deductive filters in a BL-algebra via implication totality and
linearity of the quotient algebra `FilterQuotient F`. -/
theorem blAlgebra_prelinearity_primeFilterLinear {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) :
    [IsPrimeFilter F,
      F ≠ ⊤ ∧ ∀ a b : L, (a ⇨ b) ∈ F ∨ (b ⇨ a) ∈ F,
      F ≠ ⊤ ∧ Std.Total (α := FilterQuotient F) (· ≤ ·)].TFAE := by
  tfae_have 1 → 2 := fun ⟨hne, hprime⟩ ↦ ⟨hne, fun a b ↦ hprime (a ⇨ b) (b ⇨ a) (by
    rw [HajekBLAlgebra.himp_sup_himp, ← HajekBLAlgebra.one_eq_top]; exact F.one_mem)⟩
  tfae_have 2 → 3 := fun ⟨hne, h⟩ ↦ ⟨hne, ⟨fun x y ↦ Quotient.inductionOn₂ x y h⟩⟩
  tfae_have 3 → 1 := by
    rintro ⟨hne, htot⟩; refine ⟨hne, fun a b hab ↦ ?_⟩
    have step : ∀ u v : L, u ⊔ v ∈ F → (u ⇨ v) ∈ F → v ∈ F := fun u v huv hmem ↦ by
      have hsup : u ⊔ v ≤ (u ⇨ v) ⇨ v := sup_le
        (HajekBLAlgebra.le_himp_iff.mpr (mul_comm (u ⇨ v) u ▸
          CommResiduatedLattice.mul_himp_le u v))
        (HajekBLAlgebra.le_himp_iff.mpr (HajekBLAlgebra.mul_le_right _ _))
      have himp := F.mem_of_le huv hsup
      rw [← CommResiduatedLattice.ldiv_eq_himp] at himp
      exact F.mem_of_ldiv_mem hmem himp
    rcases htot.total (filterQuotientMk F a) (filterQuotientMk F b) with h1 | h2
    · exact Or.inr (step a b hab h1)
    · exact Or.inl (step b a (sup_comm a b ▸ hab) h2)
  tfae_finish

theorem isPrimeFilter_iff_himp_mem {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) :
    IsPrimeFilter F ↔ F ≠ ⊤ ∧ ∀ a b : L, (a ⇨ b) ∈ F ∨ (b ⇨ a) ∈ F :=
  (blAlgebra_prelinearity_primeFilterLinear F).out 1 2

theorem isPrimeFilter_iff_total {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) :
    IsPrimeFilter F ↔ F ≠ ⊤ ∧ Std.Total (α := FilterQuotient F) (· ≤ ·) :=
  (blAlgebra_prelinearity_primeFilterLinear F).out 1 3

private def adjoinFilter {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) (u : L) : NormalDeductiveFilter L where
  carrier := {z : L | ∃ (n : ℕ) (p : L), p ∈ F ∧ p * u ^ n ≤ z}
  one_mem' := ⟨0, 1, F.one_mem, by simp⟩
  mem_of_le' := fun ⟨n, p, hp, hle⟩ hxy ↦ ⟨n, p, hp, hle.trans hxy⟩
  mul_mem' := fun ⟨n, p, hp, hpx⟩ ⟨m, q, hq, hqy⟩ ↦ ⟨n + m, p * q, F.mul_mem hp hq, by
    rw [pow_add]; calc (p * q) * (u ^ n * u ^ m) = (p * u ^ n) * (q * u ^ m) := by ac_rfl
      _ ≤ _ := ResiduatedLattice.mul_mono hpx hqy⟩
  inf_mem' := fun ⟨n, p, hp, hpx⟩ ⟨m, q, hq, hqy⟩ ↦ ⟨n + m, p * q, F.mul_mem hp hq, by
    rw [pow_add]; calc (p * q) * (u ^ n * u ^ m) = (p * u ^ n) * (q * u ^ m) := by ac_rfl
      _ ≤ _ := (HajekBLAlgebra.mul_le_inf _ _).trans (inf_le_inf hpx hqy)⟩
  leftConj_mem' a {x} := fun ⟨n, p, hp, hpx⟩ ↦ ⟨n, p, hp, hpx.trans (by
    rw [ResiduatedLattice.leftConj_def, HajekBLAlgebra.one_eq_top, inf_top_eq,
      CommResiduatedLattice.ldiv_eq_himp, mul_comm x a]
    exact CommResiduatedLattice.le_himp_mul a x)⟩
  rightConj_mem' a {x} := fun ⟨n, p, hp, hpx⟩ ↦ ⟨n, p, hp, hpx.trans (by
    rw [ResiduatedLattice.rightConj_def, HajekBLAlgebra.one_eq_top, inf_top_eq,
      CommResiduatedLattice.rdiv_eq_himp]
    exact CommResiduatedLattice.le_himp_mul a x)⟩

private theorem le_adjoinFilter {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) (u : L) : F ≤ adjoinFilter F u :=
  fun x hx ↦ ⟨0, x, hx, by simp⟩

private theorem mem_adjoinFilter {L : Type*} [HajekBLAlgebra L]
    (F : NormalDeductiveFilter L) (u : L) : u ∈ adjoinFilter F u :=
  ⟨1, 1, F.one_mem, by simp⟩

/-- Prime Filter Extension Theorem: every filter omitting `a` extends to a prime filter
omitting `a`. -/
theorem exists_primeFilter_notMem {L : Type*} [HajekBLAlgebra L]
    (F₀ : NormalDeductiveFilter L) {a : L} (ha : a ∉ F₀) :
    ∃ P : NormalDeductiveFilter L, F₀ ≤ P ∧ IsPrimeFilter P ∧ a ∉ P := by
  let S : Set (Set L) :=
    {s : Set L | ∃ F : NormalDeductiveFilter L, (F : Set L) = s ∧ F₀ ≤ F ∧ a ∉ F}
  have hS_chain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hchain ⟨s₀, hs₀⟩; obtain ⟨G₀, hG₀_eq, hF₀G₀, _⟩ := hc hs₀
    let bin : ∀ {x y : L}, x ∈ ⋃ s ∈ c, s → y ∈ ⋃ s ∈ c, s →
        ∃ s ∈ c, ∃ G : NormalDeductiveFilter L, (G : Set L) = s ∧ x ∈ G ∧ y ∈ G := by
      intro x y hx hy
      rcases Set.mem_iUnion₂.mp hx with ⟨s₁, hs₁, hxs₁⟩
      rcases Set.mem_iUnion₂.mp hy with ⟨s₂, hs₂, hys₂⟩
      rcases hchain.total hs₁ hs₂ with h12 | h21
      · obtain ⟨G, rfl, _, _⟩ := hc hs₂; exact ⟨_, hs₂, G, rfl, h12 hxs₁, hys₂⟩
      · obtain ⟨G, rfl, _, _⟩ := hc hs₁; exact ⟨_, hs₁, G, rfl, hxs₁, h21 hys₂⟩
    let U : NormalDeductiveFilter L :=
      { carrier := ⋃ s ∈ c, s
        one_mem' := Set.mem_biUnion hs₀ (by rw [← hG₀_eq]; exact G₀.one_mem)
        mem_of_le' := fun hx hxy ↦ by
          rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
          obtain ⟨G, rfl, _, _⟩ := hc hs; exact Set.mem_biUnion hs (G.mem_of_le hxs hxy)
        mul_mem' := fun hx hy ↦ by
          obtain ⟨s, hs, G, rfl, hxG, hyG⟩ := bin hx hy
          exact Set.mem_biUnion hs (G.mul_mem hxG hyG)
        inf_mem' := fun hx hy ↦ by
          obtain ⟨s, hs, G, rfl, hxG, hyG⟩ := bin hx hy
          exact Set.mem_biUnion hs (G.inf_mem hxG hyG)
        leftConj_mem' := fun b {_} hx ↦ by
          rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
          obtain ⟨G, rfl, _, _⟩ := hc hs; exact Set.mem_biUnion hs (G.leftConj_mem b hxs)
        rightConj_mem' := fun b {_} hx ↦ by
          rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
          obtain ⟨G, rfl, _, _⟩ := hc hs; exact Set.mem_biUnion hs (G.rightConj_mem b hxs) }
    refine ⟨(U : Set L), ⟨U, rfl, fun x hx ↦ Set.mem_biUnion hs₀ (hG₀_eq ▸ hF₀G₀ hx), ?_⟩,
      fun s hs _ hx ↦ Set.mem_biUnion hs hx⟩
    intro haU; rcases Set.mem_iUnion₂.mp haU with ⟨s, hs, has⟩
    obtain ⟨G, rfl, _, haG⟩ := hc hs; exact haG has
  obtain ⟨m, hm_sub, hm_max⟩ := zorn_subset_nonempty S hS_chain F₀ ⟨F₀, rfl, le_rfl, ha⟩
  obtain ⟨P, rfl, hF₀P, haP⟩ := hm_max.prop
  refine ⟨P, fun _ hx ↦ hm_sub hx, ?_, haP⟩
  rw [isPrimeFilter_iff_himp_mem]
  refine ⟨fun htop ↦ haP (htop ▸ NormalDeductiveFilter.mem_top a), fun x y ↦ ?_⟩
  by_contra hneither; rw [not_or] at hneither
  have hmem_of_not : ∀ u, u ∉ P → a ∈ adjoinFilter P u := fun u hu ↦ by
    by_contra hna
    have hsub := hm_max.eq_of_subset
      ⟨adjoinFilter P u, rfl, hF₀P.trans (le_adjoinFilter P _), hna⟩ (le_adjoinFilter P _)
    exact hu (show u ∈ (P : Set L) from
      hsub.symm ▸ (mem_adjoinFilter P u : u ∈ (adjoinFilter P u : Set L)))
  obtain ⟨n, p₁, hp₁, hpn⟩ := hmem_of_not (x ⇨ y) hneither.1
  obtain ⟨m, p₂, hp₂, hqm⟩ := hmem_of_not (y ⇨ x) hneither.2
  have hpa : p₁ ⊓ p₂ ≤ a := calc
    p₁ ⊓ p₂ = (p₁ ⊓ p₂) * ((x ⇨ y) ^ n ⊔ (y ⇨ x) ^ m) := by
      rw [HajekBLAlgebra.sup_pow_eq_top_of_sup_eq_top (HajekBLAlgebra.himp_sup_himp x y) n m,
        ← HajekBLAlgebra.one_eq_top, mul_one]
    _ = (p₁ ⊓ p₂) * (x ⇨ y) ^ n ⊔ (p₁ ⊓ p₂) * (y ⇨ x) ^ m := HajekBLAlgebra.mul_sup _ _ _
    _ ≤ a ⊔ a := sup_le
      ((ResiduatedLattice.mul_mono inf_le_left le_rfl).trans hpn |>.trans le_sup_left)
      ((ResiduatedLattice.mul_mono inf_le_right le_rfl).trans hqm |>.trans le_sup_right)
    _ = a := sup_idem a
  exact haP (P.mem_of_le (P.inf_mem hp₁ hp₂) hpa)

/-- Prime Filter Separation Theorem: distinct elements of a BL-algebra are separated by a
prime deductive filter quotient. -/
theorem exists_primeFilter_separating {L : Type*} [HajekBLAlgebra L] {a b : L} (hab : a ≠ b) :
    ∃ P : NormalDeductiveFilter L,
      IsPrimeFilter P ∧ filterQuotientMk P a ≠ filterQuotientMk P b := by
  have sep : ∀ {u v : L}, ¬ (u ≤ v) →
      ∃ P : NormalDeductiveFilter L, IsPrimeFilter P ∧ u ⇨ v ∉ P := fun {u v} huv ↦ by
    have hmem : u ⇨ v ∉ (⊥ : NormalDeductiveFilter L) := by
      rw [NormalDeductiveFilter.mem_bot, HajekBLAlgebra.one_eq_top, top_le_iff,
        HajekBLAlgebra.himp_eq_top_iff]; exact huv
    obtain ⟨P, _, hP, haP⟩ := exists_primeFilter_notMem (⊥ : NormalDeductiveFilter L) hmem
    exact ⟨P, hP, haP⟩
  by_cases h1 : a ≤ b
  · obtain ⟨P, hP, haP⟩ := sep (fun hba ↦ hab (le_antisymm h1 hba))
    exact ⟨P, hP, fun heq ↦ haP (by rw [← filterQuotientMk_le_iff (F := P), heq])⟩
  · obtain ⟨P, hP, haP⟩ := sep h1
    exact ⟨P, hP, fun heq ↦ haP (by rw [← filterQuotientMk_le_iff (F := P), heq])⟩

/-- Index type of prime deductive filters of `L`. -/
@[expose] def PrimeFilterIndex (L : Type*) [HajekBLAlgebra L] : Type _ :=
  {P : NormalDeductiveFilter L // IsPrimeFilter P}

instance instHajekBLAlgebraPi {ι : Type*} (Q : ι → Type*) [∀ i, HajekBLAlgebra (Q i)] :
    HajekBLAlgebra (∀ i, Q i) :=
  { mul := fun f g i ↦ f i * g i
    mul_assoc := fun f g h ↦ funext fun i ↦ mul_assoc (f i) (g i) (h i)
    one := fun _ ↦ 1
    one_mul := fun f ↦ funext fun i ↦ one_mul (f i)
    mul_one := fun f ↦ funext fun i ↦ mul_one (f i)
    mul_comm := fun f g ↦ funext fun i ↦ mul_comm (f i) (g i)
    npow := @npowRec (∀ i, Q i) ⟨fun _ ↦ 1⟩ ⟨fun f g i ↦ f i * g i⟩
    himp := fun f g i ↦ f i ⇨ g i
    mul_le_iff_le_himp := fun {f g h} ↦ by
      change (∀ i, f i * g i ≤ h i) ↔ (∀ i, g i ≤ f i ⇨ h i)
      simp only [CommResiduatedLattice.mul_le_iff_le_himp]
    one_eq_top := funext fun _ ↦ HajekBLAlgebra.one_eq_top
    inf_eq_mul_himp := fun f g ↦ funext fun i ↦ HajekBLAlgebra.inf_eq_mul_himp (f i) (g i)
    himp_sup_himp := fun f g ↦ funext fun i ↦ HajekBLAlgebra.himp_sup_himp (f i) (g i) }

/-- A BL-homomorphism `e : L → ∀ i, Q i` is a subdirect embedding when `e` is injective and every
coordinate projection `x ↦ e x i` is surjective. -/
def IsSubdirectEmbedding {L : Type*} {ι : Type*} {Q : ι → Type*}
    [HajekBLAlgebra L] [∀ i, HajekBLAlgebra (Q i)] (e : HajekBLHom L (∀ i, Q i)) : Prop :=
  Function.Injective e ∧ ∀ i : ι, Function.Surjective (fun x : L ↦ e x i)

/-- Birkhoff-Hajek Subdirect Representation Theorem: every `HajekBLAlgebra` embeds subdirectly
into a product of nontrivial linearly ordered BL-chains. -/
theorem blAlgebra_subdirect_chains (L : Type*) [HajekBLAlgebra L] :
    ∃ e : HajekBLHom L (∀ P : PrimeFilterIndex L, FilterQuotient P.1),
      IsSubdirectEmbedding e ∧
      ∀ P : PrimeFilterIndex L,
        Nontrivial (FilterQuotient P.1) ∧ Std.Total (α := FilterQuotient P.1) (· ≤ ·) := by
  let e : HajekBLHom L (∀ P : PrimeFilterIndex L, FilterQuotient P.1) :=
    { toFun := fun x P ↦ filterQuotientMk P.1 x, map_bot' := funext fun _ ↦ rfl,
      map_top' := funext fun _ ↦ rfl, map_inf' := fun _ _ ↦ funext fun _ ↦ rfl,
      map_sup' := fun _ _ ↦ funext fun _ ↦ rfl, map_mul' := fun _ _ ↦ funext fun _ ↦ rfl,
      map_himp' := fun _ _ ↦ funext fun _ ↦ rfl }
  refine ⟨e, ⟨fun x y hxy ↦ ?_, fun P q ↦ filterQuotientMk_surjective P.1 q⟩, fun P ↦
    ⟨(nontrivial_filterQuotient_iff P.1).mpr P.2.1, ((isPrimeFilter_iff_total P.1).mp P.2).2⟩⟩
  by_contra hne; obtain ⟨P, hP, hsep⟩ := exists_primeFilter_separating hne
  exact hsep (congrFun hxy ⟨P, hP⟩)

/-- Named BL-algebra structure on `Bool` (avoiding global instances on `Bool`). -/
@[instance_reducible]
noncomputable def boolHajekBLAlgebra : HajekBLAlgebra Bool :=
  { mul := (· && ·), mul_assoc := by decide, one := true, one_mul := by decide,
    mul_one := by decide, mul_comm := by decide, npow := fun n b ↦ if n = 0 then true else b,
    npow_zero _ := rfl, npow_succ n b := by cases n <;> cases b <;> rfl,
    mul_le_iff_le_himp := by decide, one_eq_top := rfl, inf_eq_mul_himp := by decide,
    himp_sup_himp := by decide }

/-- Named product BL-algebra structure on `L₁ × L₂`. -/
@[instance_reducible]
def prodHajekBLAlgebra {L₁ L₂ : Type*} [HajekBLAlgebra L₁] [HajekBLAlgebra L₂] :
    HajekBLAlgebra (L₁ × L₂) :=
  { mul := fun x y ↦ (x.1 * y.1, x.2 * y.2),
    mul_assoc := fun x y z ↦ Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _),
    one := (1, 1), one_mul := fun _ ↦ Prod.ext (one_mul _) (one_mul _),
    mul_one := fun _ ↦ Prod.ext (mul_one _) (mul_one _),
    mul_comm := fun _ _ ↦ Prod.ext (mul_comm _ _) (mul_comm _ _),
    npow := @npowRec (L₁ × L₂) ⟨(1, 1)⟩ ⟨fun x y ↦ (x.1 * y.1, x.2 * y.2)⟩,
    himp := fun x y ↦ (x.1 ⇨ y.1, x.2 ⇨ y.2),
    mul_le_iff_le_himp := fun {x y z} ↦ by
      change x.1 * y.1 ≤ z.1 ∧ x.2 * y.2 ≤ z.2 ↔ y.1 ≤ x.1 ⇨ z.1 ∧ y.2 ≤ x.2 ⇨ z.2
      rw [CommResiduatedLattice.mul_le_iff_le_himp, CommResiduatedLattice.mul_le_iff_le_himp],
    one_eq_top := Prod.ext HajekBLAlgebra.one_eq_top HajekBLAlgebra.one_eq_top,
    inf_eq_mul_himp := fun a b ↦ Prod.ext (HajekBLAlgebra.inf_eq_mul_himp a.1 b.1)
      (HajekBLAlgebra.inf_eq_mul_himp a.2 b.2),
    himp_sup_himp := fun a b ↦ Prod.ext (HajekBLAlgebra.himp_sup_himp a.1 b.1)
      (HajekBLAlgebra.himp_sup_himp a.2 b.2) }

/-- Concrete subdirect representation witness on the non-linear BL-algebra `Bool × Bool`. -/
theorem blAlgebra_subdirect_chains_bool_prod_witness :
    let _ := boolHajekBLAlgebra
    let _ := prodHajekBLAlgebra (L₁ := Bool) (L₂ := Bool)
    ¬ Std.Total (α := Bool × Bool) (· ≤ ·) ∧
    ∃ e : HajekBLHom (Bool × Bool)
        (∀ P : PrimeFilterIndex (Bool × Bool), FilterQuotient P.1),
      IsSubdirectEmbedding e ∧
      ∀ P : PrimeFilterIndex (Bool × Bool),
        Nontrivial (FilterQuotient P.1) ∧ Std.Total (α := FilterQuotient P.1) (· ≤ ·) := by
  let _ := boolHajekBLAlgebra; let _ := prodHajekBLAlgebra (L₁ := Bool) (L₂ := Bool)
  refine ⟨fun htot ↦ ?_, blAlgebra_subdirect_chains (Bool × Bool)⟩
  rcases htot.total (true, false) (false, true) with h | h <;> exact absurd h (by decide)

/-! ## Section 3: Completeness of Godel-Dummett Logic over `[0, 1]_G` -/

section GodelDummettCompleteness

/-- Named Heyting algebra structure on `unitInterval` induced by the Godel t-norm residual. -/
@[instance_reducible]
noncomputable def godelUnitIntervalHeytingAlgebra : HeytingAlgebra unitInterval :=
  HeytingAlgebra.ofHImp TNorm.godel.resid fun a b c ↦ by
    rw [TNorm.le_resid_iff TNorm.godel TNorm.continuous_godel]
    change TNorm.godel a b ≤ c ↔ a ⊓ b ≤ c; rw [TNorm.godel_apply]

/-- Named Heyting algebra structure on `TNormAlg TNorm.godel` induced by `isGodelBL_godel`. -/
@[instance_reducible]
noncomputable def tNormAlgGodelHeytingAlgebra : HeytingAlgebra (TNormAlg TNorm.godel) :=
  toHeytingAlgebra isGodelBL_godel

private noncomputable def tNormAlgGodelToUnitHeytingHom :
    @HeytingHom (TNormAlg TNorm.godel) unitInterval
      tNormAlgGodelHeytingAlgebra godelUnitIntervalHeytingAlgebra :=
  let _ := tNormAlgGodelHeytingAlgebra; let _ := godelUnitIntervalHeytingAlgebra
  { toFun := TNormAlg.val, map_bot' := rfl, map_inf' := tnormAlg_inf_val,
    map_sup' := tnormAlg_sup_val, map_himp' _ _ := rfl }

private noncomputable def unitToTNormAlgGodelHeytingHom :
    @HeytingHom unitInterval (TNormAlg TNorm.godel)
      godelUnitIntervalHeytingAlgebra tNormAlgGodelHeytingAlgebra :=
  let _ := tNormAlgGodelHeytingAlgebra; let _ := godelUnitIntervalHeytingAlgebra
  { toFun := TNormAlg.mk, map_bot' := rfl,
    map_inf' a b := TNormAlg.ext (tnormAlg_inf_val ⟨a⟩ ⟨b⟩).symm,
    map_sup' a b := TNormAlg.ext (tnormAlg_sup_val ⟨a⟩ ⟨b⟩).symm, map_himp' _ _ := rfl }

theorem heytingValid_tNormAlgGodel_iff {P : Type*} {φ : IntFormula P} :
    @HeytingValid (TNormAlg TNorm.godel) tNormAlgGodelHeytingAlgebra P φ ↔
      @HeytingValid unitInterval godelUnitIntervalHeytingAlgebra P φ := by
  let _ := tNormAlgGodelHeytingAlgebra; let _ := godelUnitIntervalHeytingAlgebra
  refine ⟨fun h v ↦ ?_, fun h v ↦ TNormAlg.ext ?_⟩
  · have hcomp : v = tNormAlgGodelToUnitHeytingHom ∘ (unitToTNormAlgGodelHeytingHom ∘ v) := rfl
    rw [hcomp, ← HeytingHomClass.map_intFormula_eval, h, map_top]
  · change tNormAlgGodelToUnitHeytingHom (φ.eval v) = 1
    rw [HeytingHomClass.map_intFormula_eval, h]; rfl

private noncomputable def dyadicTerm {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Encodable Q]
    (x q : Q) : ℝ := by
  classical exact if ⊥ < q ∧ q ≤ x then (1 / 2 : ℝ) ^ (Encodable.encode q + 2) else 0

private theorem dyadicTerm_nonneg {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Encodable Q]
    (x q : Q) : 0 ≤ dyadicTerm x q := by
  classical unfold dyadicTerm; split_ifs <;> positivity

private theorem dyadicTerm_le {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Encodable Q]
    (x q : Q) : dyadicTerm x q ≤ (1 / 2 : ℝ) ^ (Encodable.encode q + 2) := by
  classical unfold dyadicTerm; split_ifs <;> [exact le_rfl; positivity]

private theorem dyadicTerm_eq_zero {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Encodable Q]
    {x q : Q} (h : ¬ (⊥ < q ∧ q ≤ x)) : dyadicTerm x q = 0 := by
  classical unfold dyadicTerm; exact ite_eq_right_iff.mpr fun h1 ↦ False.elim (h h1)

private theorem dyadicTerm_eq_pow {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Encodable Q]
    {x q : Q} (h : ⊥ < q ∧ q ≤ x) :
    dyadicTerm x q = (1 / 2 : ℝ) ^ (Encodable.encode q + 2) := by
  classical unfold dyadicTerm; exact ite_eq_left_iff.mpr fun h1 ↦ False.elim (h1 h)

private noncomputable def dyadicVal {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Encodable Q]
    (x : Q) : ℝ := by
  classical exact if x = ⊤ then 1 else ∑' q : Q, dyadicTerm x q

private theorem dyadicVal_top {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Encodable Q] :
    dyadicVal (⊤ : Q) = 1 := by classical unfold dyadicVal; simp

private theorem dyadicVal_of_ne_top {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Encodable Q]
    {x : Q} (hx : x ≠ ⊤) : dyadicVal x = ∑' q : Q, dyadicTerm x q := by
  classical unfold dyadicVal; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

private theorem summable_pow_two_add {Q : Type*} [Encodable Q] :
    Summable fun q : Q ↦ (1 / 2 : ℝ) ^ (Encodable.encode q + 2) := by
  convert (summable_geometric_two_encode (ι := Q)).mul_right ((1 / 2 : ℝ) ^ 2) using 1
  ext q; rw [pow_add]

private theorem dyadicVal_summable {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Encodable Q]
    (x : Q) : Summable fun q : Q ↦ dyadicTerm x q :=
  Summable.of_nonneg_of_le (dyadicTerm_nonneg x) (dyadicTerm_le x) summable_pow_two_add

private theorem dyadicVal_le_half {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Encodable Q]
    {x : Q} (hx : x ≠ ⊤) : dyadicVal x ≤ 1 / 2 := by
  rw [dyadicVal_of_ne_top hx]
  calc ∑' q : Q, dyadicTerm x q
      ≤ ∑' q : Q, (1 / 2 : ℝ) ^ (Encodable.encode q + 2) :=
        (dyadicVal_summable x).tsum_le_tsum (dyadicTerm_le x) summable_pow_two_add
    _ = (∑' q : Q, (1 / 2 : ℝ) ^ Encodable.encode q) * (1 / 2 : ℝ) ^ 2 := by
        rw [← tsum_mul_right]; exact tsum_congr fun q ↦ pow_add _ _ _
    _ ≤ (∑' n : ℕ, (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ 2 := by
        gcongr; exact tsum_comp_le_tsum_of_inj summable_geometric_two (fun _ ↦ by positivity)
          Encodable.encode_injective
    _ = 1 / 2 := by rw [tsum_geometric_two]; norm_num

private theorem dyadicVal_mem {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Encodable Q]
    (x : Q) : dyadicVal x ∈ unitInterval := by
  by_cases hx : x = ⊤
  · subst hx; rw [dyadicVal_top]; exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨by rw [dyadicVal_of_ne_top hx]; exact tsum_nonneg (dyadicTerm_nonneg x),
      (dyadicVal_le_half hx).trans (by norm_num)⟩

/-- Order-embedding of a countable nontrivial linear Heyting algebra `Q` into `[0, 1]_G`. -/
noncomputable def dyadicEmbed {Q : Type*} [HeytingAlgebra Q] [Countable Q] (x : Q) :
    unitInterval :=
  let _ := Encodable.ofCountable Q; ⟨dyadicVal x, dyadicVal_mem x⟩

theorem dyadicEmbed_strictMono {Q : Type*} [HeytingAlgebra Q] [Countable Q] :
    StrictMono (dyadicEmbed (Q := Q)) := by
  let _ := Encodable.ofCountable Q
  intro x y hxy; change dyadicVal x < dyadicVal y
  by_cases hy : y = ⊤
  · subst hy; exact (dyadicVal_le_half hxy.ne).trans_lt (by rw [dyadicVal_top]; norm_num)
  · rw [dyadicVal_of_ne_top (hxy.trans_le le_top).ne, dyadicVal_of_ne_top hy]
    refine (dyadicVal_summable x).tsum_lt_tsum (i := y) (fun q ↦ ?_) ?_ (dyadicVal_summable y)
    · by_cases hq : ⊥ < q ∧ q ≤ x
      · rw [dyadicTerm_eq_pow hq, dyadicTerm_eq_pow ⟨hq.1, hq.2.trans hxy.le⟩]
      · rw [dyadicTerm_eq_zero hq]; exact dyadicTerm_nonneg y q
    · rw [dyadicTerm_eq_zero (fun h ↦ hxy.not_ge h.2),
        dyadicTerm_eq_pow ⟨bot_le.trans_lt hxy, le_rfl⟩]
      positivity

/-- Injective Heyting algebra homomorphism from any countable nontrivial linear Heyting
algebra `Q` into `godelUnitIntervalHeytingAlgebra`. -/
noncomputable def dyadicEmbedHeytingHom {Q : Type*} [HeytingAlgebra Q]
    [Std.Total (α := Q) (· ≤ ·)] [Nontrivial Q] [Countable Q] :
    @HeytingHom Q unitInterval _ godelUnitIntervalHeytingAlgebra :=
  let _ := godelUnitIntervalHeytingAlgebra; let _ := Encodable.ofCountable Q
  { toFun := dyadicEmbed
    map_bot' := Subtype.ext (by
      change dyadicVal (⊥ : Q) = 0
      rw [dyadicVal_of_ne_top (bot_ne_top : (⊥ : Q) ≠ ⊤)]
      simp only [dyadicTerm_eq_zero (fun h ↦ lt_irrefl (⊥ : Q) (h.1.trans_le h.2)), tsum_zero])
    map_inf' := fun a b ↦ by
      rcases (‹Std.Total (α := Q) (· ≤ ·)›).total a b with h | h
      · rw [inf_eq_left.mpr h, inf_eq_left.mpr (dyadicEmbed_strictMono.monotone h)]
      · rw [inf_eq_right.mpr h, inf_eq_right.mpr (dyadicEmbed_strictMono.monotone h)]
    map_sup' := fun a b ↦ by
      rcases (‹Std.Total (α := Q) (· ≤ ·)›).total a b with h | h
      · rw [sup_eq_right.mpr h, sup_eq_right.mpr (dyadicEmbed_strictMono.monotone h)]
      · rw [sup_eq_left.mpr h, sup_eq_left.mpr (dyadicEmbed_strictMono.monotone h)]
    map_himp' := fun a b ↦ by
      by_cases hab : a ≤ b
      · rw [himp_eq_top_iff.mpr hab]; apply Subtype.ext
        change dyadicVal (⊤ : Q) = (TNorm.godel.resid (dyadicEmbed a) (dyadicEmbed b) : ℝ)
        rw [dyadicVal_top, TNorm.resid_godel, godelImplication_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd (dyadicEmbed_strictMono.monotone hab) h]; rfl
      · have hba : b < a := lt_of_le_of_ne
          (((‹Std.Total (α := Q) (· ≤ ·)›).total a b).resolve_left hab) (fun h ↦ hab h.ge)
        have himp_eq : a ⇨ b = b := le_antisymm ?_ (le_himp_iff.mpr inf_le_left)
        · rw [himp_eq]; apply Subtype.ext
          change (dyadicEmbed b : ℝ) = (TNorm.godel.resid (dyadicEmbed a) (dyadicEmbed b) : ℝ)
          rw [TNorm.resid_godel, godelImplication_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd (dyadicEmbed_strictMono hba) (not_lt_of_ge h)]
        · rcases (‹Std.Total (α := Q) (· ≤ ·)›).total a (a ⇨ b) with h | h
          · exact False.elim (hab (by
              simpa [inf_eq_left.mpr h] using (inf_himp_le (a := a) (b := b))))
          · exact (inf_eq_right.mpr h).symm ▸ (inf_himp_le (a := a) (b := b)) }

theorem dyadicEmbedHeytingHom_injective {Q : Type*} [HeytingAlgebra Q]
    [Std.Total (α := Q) (· ≤ ·)] [Nontrivial Q] [Countable Q] :
    Function.Injective (dyadicEmbedHeytingHom (Q := Q)) := fun a b hab ↦ by
  rcases (‹Std.Total (α := Q) (· ≤ ·)›).total a b with h | h
  · rcases lt_or_eq_of_le h with hlt | rfl
    · exact absurd hab (dyadicEmbed_strictMono hlt).ne
    · rfl
  · rcases lt_or_eq_of_le h with hlt | rfl
    · exact absurd hab.symm (dyadicEmbed_strictMono hlt).ne
    · rfl

private def encodeIntFormula {P : Type*} [Encodable P] : IntFormula P → ℕ
  | .var p => Nat.pair 0 (Encodable.encode p)
  | .bot => Nat.pair 1 0
  | .and φ ψ => Nat.pair 2 (Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ))
  | .or φ ψ => Nat.pair 3 (Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ))
  | .imp φ ψ => Nat.pair 4 (Nat.pair (encodeIntFormula φ) (encodeIntFormula ψ))

theorem countable_intFormula {P : Type*} [Countable P] : Countable (IntFormula P) := by
  let _ := Encodable.ofCountable P
  refine Function.Injective.countable (f := encodeIntFormula (P := P)) fun φ ↦ ?_
  induction φ with
  | var p => intro ψ h; cases ψ with
    | var q =>
      simp only [encodeIntFormula, Nat.pair_eq_pair, Encodable.encode_inj] at h; rw [h.2]
    | _ => simp only [encodeIntFormula, Nat.pair_eq_pair] at h; exact absurd h.1 (by decide)
  | bot => intro ψ h; cases ψ with
    | bot => rfl
    | _ => simp only [encodeIntFormula, Nat.pair_eq_pair] at h; exact absurd h.1 (by decide)
  | and _ _ iha ihb => intro ψ h; cases ψ with
    | and _ _ => simp only [encodeIntFormula, Nat.pair_eq_pair] at h; rw [iha h.2.1, ihb h.2.2]
    | _ => simp only [encodeIntFormula, Nat.pair_eq_pair] at h; exact absurd h.1 (by decide)
  | or _ _ iha ihb => intro ψ h; cases ψ with
    | or _ _ => simp only [encodeIntFormula, Nat.pair_eq_pair] at h; rw [iha h.2.1, ihb h.2.2]
    | _ => simp only [encodeIntFormula, Nat.pair_eq_pair] at h; exact absurd h.1 (by decide)
  | imp _ _ iha ihb => intro ψ h; cases ψ with
    | imp _ _ => simp only [encodeIntFormula, Nat.pair_eq_pair] at h; rw [iha h.2.1, ihb h.2.2]
    | _ => simp only [encodeIntFormula, Nat.pair_eq_pair] at h; exact absurd h.1 (by decide)

theorem gdProvable_countable_complete {P : Type*} [Countable P] {Γ : Set (IntFormula P)}
    {φ : IntFormula P} (hnot : ¬ IntFormula.GDProvable Γ φ) :
    let _ := godelUnitIntervalHeytingAlgebra
    ∃ v : P → unitInterval, IntFormula.ModelsTheory v Γ ∧ φ.eval v ≠ ⊤ := by
  let _ := godelUnitIntervalHeytingAlgebra
  let A := IntLindenbaum (Γ ∪ IntFormula.dummettSet P)
  have hb : ¬ ((⊤ : A) ≤ IntLindenbaum.mk (Γ ∪ IntFormula.dummettSet P) φ) := fun hle ↦
    hnot (IntLindenbaum.mk_eq_top_iff.mp (top_unique hle))
  obtain ⟨F, _, hOp, _, hnotle⟩ :=
    HeytingAlgebra.exists_subdirectlyIrreducible_quotient_separating hb
  have : Countable (IntFormula P) := countable_intFormula
  have : Countable A := Quotient.countable
  have : Countable F.HeytingQuotient := Quotient.countable
  have hnt : Nontrivial F.HeytingQuotient :=
    ⟨⟨F.heytingMk (IntLindenbaum.mk _ φ), ⊤, fun heq ↦ hnotle (by rw [heq]; exact le_top)⟩⟩
  have htot : Std.Total (α := F.HeytingQuotient) (· ≤ ·) := ⟨fun x y ↦ by
    obtain ⟨u, rfl⟩ := F.heytingMk_surjective x
    obtain ⟨v, rfl⟩ := F.heytingMk_surjective y
    have htop : (F.heytingMk u ⇨ F.heytingMk v) ⊔ (F.heytingMk v ⇨ F.heytingMk u) = ⊤ := by
      rw [← map_himp, ← map_himp, ← map_sup,
        IntFormula.GDProvable.lindenbaum_prelinear Γ u v, map_top]
    simpa [himp_eq_top_iff] using hOp.sup_eq_top_iff.mp htop⟩
  let h : @HeytingHom A unitInterval _ godelUnitIntervalHeytingAlgebra :=
    dyadicEmbedHeytingHom.comp F.heytingMk
  have heval : ∀ χ : IntFormula P,
      χ.eval (fun p ↦ h (IntLindenbaum.mk _ (.var p))) = h (IntLindenbaum.mk _ χ) := fun χ ↦ by
    change χ.eval (h ∘ fun p ↦ IntLindenbaum.mk _ (.var p)) = _
    rw [← HeytingHomClass.map_intFormula_eval, IntLindenbaum.eval_mk_var]
  refine ⟨fun p ↦ h (IntLindenbaum.mk _ (.var p)), fun ψ hψ ↦ ?_, fun htop ↦ hnotle ?_⟩
  · rw [heval, IntLindenbaum.mk_eq_top_iff.mpr (IntFormula.GDProvable.hyp hψ), map_top]
  · rw [heval] at htop
    have hinj := dyadicEmbedHeytingHom_injective (Q := F.HeytingQuotient)
    have hq : F.heytingMk (IntLindenbaum.mk _ φ) = ⊤ :=
      hinj (htop.trans (map_top (dyadicEmbedHeytingHom (Q := F.HeytingQuotient))).symm)
    rw [hq]; exact le_top

theorem intFormula_varSet_countable {P : Type*} (φ : IntFormula P) : φ.varSet.Countable := by
  induction φ with
  | var p => exact Set.countable_singleton p
  | bot => exact Set.countable_empty
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ih₁.union ih₂

private theorem intFormula_map_comp_eq_of_eq_on_varSet {P Q : Type*} {f : P → Q} {g : Q → P}
    {φ : IntFormula P} (h : ∀ p ∈ φ.varSet, g (f p) = p) : (φ.map f).map g = φ := by
  induction φ with
  | var p => exact congrArg IntFormula.var (h p rfl)
  | bot => rfl
  | and _ _ ih₁ ih₂ =>
    exact congrArg₂ IntFormula.and (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))
  | or _ _ ih₁ ih₂ =>
    exact congrArg₂ IntFormula.or (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))
  | imp _ _ ih₁ ih₂ =>
    exact congrArg₂ IntFormula.imp (ih₁ fun p hp ↦ h p (Set.mem_union_left _ hp))
      (ih₂ fun p hp ↦ h p (Set.mem_union_right _ hp))

private theorem gdProvable_map {P Q : Type*} (f : P → Q) {Γ : Set (IntFormula P)}
    {φ : IntFormula P} (h : IntFormula.GDProvable Γ φ) :
    IntFormula.GDProvable (IntFormula.map f '' Γ) (φ.map f) := by
  refine (IntProvable.map f h).mono ?_
  rintro _ ⟨θ, hΓ | ⟨α, β, rfl⟩, rfl⟩
  · exact Set.mem_union_left _ ⟨θ, hΓ, rfl⟩
  · exact Set.mem_union_right _ ⟨α.map f, β.map f, rfl⟩

/-- Strong countable completeness of Godel-Dummett logic over `[0, 1]_G`: for any countable
theory `Γ` (over any variable type `P`), `Γ ⊢_GD φ` iff every `[0, 1]_G`-model of `Γ` satisfies
`φ`. -/
theorem godelDummett_strong_countable_complete {P : Type*} {Γ : Set (IntFormula P)}
    (hΓ : Γ.Countable) {φ : IntFormula P} :
    let _ := godelUnitIntervalHeytingAlgebra
    IntFormula.GDProvable Γ φ ↔
      ∀ v : P → unitInterval, IntFormula.ModelsTheory v Γ → φ.eval v = ⊤ := by
  let _ := godelUnitIntervalHeytingAlgebra
  refine ⟨fun h v hv ↦ h.eval_eq_top (fun a b ↦ ?_) hv, fun h ↦ ?_⟩
  · rcases le_total a b with hab | hba
    · rw [himp_eq_top_iff.mpr hab, top_sup_eq]
    · rw [himp_eq_top_iff.mpr hba, sup_top_eq]
  · by_contra hnot
    by_cases hne : Nonempty P
    · classical
      let p₀ : P := Classical.arbitrary P
      let S : Set P := φ.varSet ∪ ⋃ ψ ∈ Γ, ψ.varSet
      have hS : S.Countable := (intFormula_varSet_countable φ).union
        (hΓ.biUnion fun ψ _ ↦ intFormula_varSet_countable ψ)
      have : Countable S := hS.to_subtype
      let proj : P → Option S := fun p ↦ if hp : p ∈ S then some ⟨p, hp⟩ else none
      let liftVar : Option S → P := fun | some ⟨p, _⟩ => p | none => p₀
      have lift_proj : ∀ p ∈ S, liftVar (proj p) = p := fun p hpS ↦ by
        dsimp only [proj]; split_ifs; rfl
      have hnot' : ¬ IntFormula.GDProvable (IntFormula.map proj '' Γ) (φ.map proj) := by
        intro hp
        have hp' := gdProvable_map liftVar hp
        have hφ : (φ.map proj).map liftVar = φ :=
          intFormula_map_comp_eq_of_eq_on_varSet fun p hm ↦ lift_proj p (Set.mem_union_left _ hm)
        have himg : IntFormula.map liftVar '' (IntFormula.map proj '' Γ) = Γ := by
          ext χ; constructor
          · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
            rwa [intFormula_map_comp_eq_of_eq_on_varSet fun p hm ↦
              lift_proj p (Set.mem_union_right _ (Set.mem_biUnion hψ hm))]
          · intro hχ
            refine ⟨χ.map proj, ⟨χ, hχ, rfl⟩, intFormula_map_comp_eq_of_eq_on_varSet fun p hm ↦
              lift_proj p (Set.mem_union_right _ (Set.mem_biUnion hχ hm))⟩
        rw [hφ, himg] at hp'; exact hnot hp'
      obtain ⟨w, hwΓ, hwφ⟩ := gdProvable_countable_complete hnot'
      refine hwφ ?_
      have hv := h (w ∘ proj) fun ψ hψ ↦ by
        rw [← IntFormula.eval_map]; exact hwΓ _ ⟨ψ, hψ, rfl⟩
      rwa [IntFormula.eval_map]
    · have : IsEmpty P := not_nonempty_iff.mp hne
      obtain ⟨v, hvΓ, hvφ⟩ := gdProvable_countable_complete hnot
      exact hvφ (h v hvΓ)

/-- Strong countable completeness of Godel-Dummett logic over `TNormAlg TNorm.godel`. -/
theorem godelDummett_strong_countable_complete_tNormAlg {P : Type*} {Γ : Set (IntFormula P)}
    (hΓ : Γ.Countable) {φ : IntFormula P} :
    let _ := tNormAlgGodelHeytingAlgebra
    IntFormula.GDProvable Γ φ ↔
      ∀ v : P → TNormAlg TNorm.godel, IntFormula.ModelsTheory v Γ → φ.eval v = ⊤ := by
  let _ := tNormAlgGodelHeytingAlgebra; let _ := godelUnitIntervalHeytingAlgebra
  have hcc := godelDummett_strong_countable_complete (φ := φ) hΓ
  dsimp only at hcc
  rw [hcc]
  constructor
  · intro h v hv; apply TNormAlg.ext; change tNormAlgGodelToUnitHeytingHom (φ.eval v) = 1
    rw [HeytingHomClass.map_intFormula_eval]
    exact h (tNormAlgGodelToUnitHeytingHom ∘ v) fun ψ hψ ↦ by
      rw [← HeytingHomClass.map_intFormula_eval, hv ψ hψ]; rfl
  · intro h v hv
    have hv' := h (unitToTNormAlgGodelHeytingHom ∘ v) fun ψ hψ ↦ by
      rw [← HeytingHomClass.map_intFormula_eval, hv ψ hψ]; rfl
    rw [← HeytingHomClass.map_intFormula_eval] at hv'
    exact (congrArg tNormAlgGodelToUnitHeytingHom hv').trans (map_top _)

/-- Unification of Godel-Dummett provability, linear Heyting validity, `[0, 1]_G` validity,
`TNormAlg TNorm.godel` validity, and linear Kripke frame validity. -/
theorem godelDummettLogic_linearHeyting_complete.{u} {P : Type u} (φ : IntFormula P) :
    [IntFormula.GDProvable (∅ : Set (IntFormula P)) φ,
      ∀ (H : Type u) [HeytingAlgebra H], Std.Total (α := H) (· ≤ ·) → HeytingValid H φ,
      @HeytingValid unitInterval godelUnitIntervalHeytingAlgebra P φ,
      @HeytingValid (TNormAlg TNorm.godel) tNormAlgGodelHeytingAlgebra P φ,
      ∀ (W : Type u) [LinearOrder W], IntFormula.KripkeValidOn W φ].TFAE := by
  tfae_have 1 → 2 := fun h H _ htot ↦
    IntFormula.GDProvable.empty_iff_forall_prelinear_heytingValid.mp h H fun a b ↦ by
      rcases htot.total a b with h1 | h2
      · rw [himp_eq_top_iff.mpr h1, top_sup_eq]
      · rw [himp_eq_top_iff.mpr h2, sup_top_eq]
  tfae_have 2 → 3 := fun h v ↦ by
    let _ := godelUnitIntervalHeytingAlgebra
    let hom : @HeytingHom unitInterval (ULift.{u, 0} unitInterval) _ _ :=
      { toFun := ULift.up, map_bot' := rfl, map_inf' _ _ := rfl,
        map_sup' _ _ := rfl, map_himp' _ _ := rfl }
    have hv := h (ULift.{u, 0} unitInterval) ⟨fun a b ↦ le_total a.down b.down⟩ (hom ∘ v)
    rw [← HeytingHomClass.map_intFormula_eval hom v φ] at hv
    exact congrArg ULift.down hv
  tfae_have 3 → 4 := heytingValid_tNormAlgGodel_iff.mpr
  tfae_have 4 → 1 := fun h ↦
    (godelDummett_strong_countable_complete_tNormAlg Set.countable_empty).mpr fun v _ ↦ h v
  tfae_have 1 ↔ 5 := IntFormula.GDProvable.empty_iff_forall_linearOrder_kripkeValidOn
  tfae_finish

theorem gdProvable_iff_heytingValid_godelUnitInterval {P : Type*} (φ : IntFormula P) :
    IntFormula.GDProvable (∅ : Set (IntFormula P)) φ ↔
      @HeytingValid unitInterval godelUnitIntervalHeytingAlgebra P φ :=
  (godelDummettLogic_linearHeyting_complete φ).out 1 3

theorem gdProvable_iff_heytingValid_tNormAlgGodel {P : Type*} (φ : IntFormula P) :
    IntFormula.GDProvable (∅ : Set (IntFormula P)) φ ↔
      @HeytingValid (TNormAlg TNorm.godel) tNormAlgGodelHeytingAlgebra P φ :=
  (godelDummettLogic_linearHeyting_complete φ).out 1 4

/-- Separation witness: Dummett's prelinearity axiom is GD-provable but not IPC-provable. -/
theorem dummett_gdProvable_not_intProvable {P : Type*} {p q : P} (hpq : p ≠ q) :
    IntFormula.GDProvable (∅ : Set (IntFormula P)) (IntFormula.dummett (.var p) (.var q)) ∧
      ¬ IntProvable (∅ : Set (IntFormula P)) (IntFormula.dummett (.var p) (.var q)) :=
  ⟨IntFormula.GDProvable.axDummett (.var p) (.var q), IntProvable.not_intProvable_empty_dummett hpq⟩

/-- Separation witness: excluded middle is classically provable (`CPC`) but not GD-provable. -/
theorem em_classic_not_gdProvable {P : Type*} (p : P) :
    ClassicIntProvable (∅ : Set (IntFormula P)) ((IntFormula.var p).or (IntFormula.var p).neg) ∧
      ¬ IntFormula.GDProvable (∅ : Set (IntFormula P))
        ((IntFormula.var p).or (IntFormula.var p).neg) := by
  refine ⟨ClassicIntProvable.iff_forall_eval_eq_top.mpr fun B _ v _ ↦ by
    simp [IntFormula.eval_or, IntFormula.eval_neg, sup_compl_eq_top], fun h ↦ ?_⟩
  let _ := godelUnitIntervalHeytingAlgebra
  have hv := (gdProvable_iff_heytingValid_godelUnitInterval _).mp h (fun _ ↦ halfUnitInterval)
  have hneg : (halfUnitInterval : unitInterval)ᶜ = 0 := by
    change TNorm.godel.resid halfUnitInterval 0 = 0
    rw [TNorm.resid_godel, godelImplication_apply]
    exact ite_eq_right_iff.mpr fun hle ↦
      absurd (Subtype.coe_le_coe.mpr hle) (not_le.mpr half_val_pos)
  simp only [IntFormula.eval_or, IntFormula.eval_var, IntFormula.eval_neg, hneg] at hv
  have hmax : halfUnitInterval = ⊤ := by
    rw [← hv, eq_comm]; exact max_eq_left (unitInterval.nonneg halfUnitInterval)
  have hh := congrArg (fun z : unitInterval ↦ (z : ℝ)) hmax
  change (halfUnitInterval : ℝ) = ((⊤ : unitInterval) : ℝ) at hh
  rw [coe_halfUnitInterval, Set.Icc.coe_top] at hh; norm_num at hh

end GodelDummettCompleteness

end Logic.EliasHajekSambin
