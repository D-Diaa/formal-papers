module

public import Mathlib.Order.Setoid.Basic

/-!
# Skew Lattices, Green's $\mathcal{D}$-Quotient, and Leech's Principal-Cone Theorem

This module develops the order-theoretic and algebraic foundations of skew lattices and strongly
distributive skew lattices:

- **Skew lattices**: `PaperLib.SkewLattice` and `PaperLib.StronglyDistributiveSkewLattice`, with
  two-sided absorption and strong distributivity of `⊓` over `⊔`.
- **Green's $\mathcal{D}$-relation & commutative shadow**: `PaperLib.SkewLattice.GreensD`,
  `PaperLib.SkewLattice.greensDSetoid`, `PaperLib.SkewLattice.Quotient`,
  `PaperLib.SkewLattice.proj`, and `PaperLib.SkewLattice.Quotient.instDistribLattice`, constructing
  the maximal distributive lattice quotient $L / \mathcal{D}$.
- **Natural partial order & Leech's theorem**: `PaperLib.SkewLattice.NatLE`,
  `PaperLib.SkewLattice.toPartialOrder`, `PaperLib.SkewLattice.PrincipalCone`,
  `PaperLib.SkewLattice.PrincipalCone.instDistribLattice`, and
  `PaperLib.SkewLattice.comm_of_isTop`.
- **Top $\mathcal{D}$-class & commuting subsets**: `PaperLib.SkewLattice.IsTopElem`,
  `PaperLib.SkewLattice.isTopElem_of_greensD`, `PaperLib.SkewLattice.sandwichCone`,
  `PaperLib.SkewLattice.principalConeOrderIsoOfTop`, and `PaperLib.SkewLattice.Commuting`.

## Main definitions

- `PaperLib.SkewLattice`, `PaperLib.StronglyDistributiveSkewLattice`: skew lattices and strongly
  distributive skew lattices.
- `PaperLib.SkewLattice.GreensD`, `PaperLib.SkewLattice.greensDSetoid`,
  `PaperLib.SkewLattice.Quotient`, `PaperLib.SkewLattice.proj`,
  `PaperLib.SkewLattice.Quotient.instDistribLattice`: Green's $\mathcal{D}$-congruence and
  distributive lattice quotient $L / \mathcal{D}$.
- `PaperLib.SkewLattice.NatLE`, `PaperLib.SkewLattice.toPartialOrder`,
  `PaperLib.SkewLattice.PrincipalCone`, `PaperLib.SkewLattice.PrincipalCone.instDistribLattice`:
  natural partial order and Leech's principal-cone distributive lattice.
- `PaperLib.SkewLattice.IsTopElem`, `PaperLib.SkewLattice.sandwichCone`,
  `PaperLib.SkewLattice.principalConeOrderIsoOfTop`, `PaperLib.SkewLattice.Commuting`: top
  $\mathcal{D}$-class, sandwich projection, principal-cone order isomorphisms between top
  elements, and commuting subsets.

## Main results

- `PaperLib.SkewLattice.inf_comm_of_natLE`, `PaperLib.SkewLattice.sup_comm_of_natLE`,
  `PaperLib.SkewLattice.normal_band_inf`: local commutativity on principal cones and the normal
  band law.
- `PaperLib.SkewLattice.greensD_inf`, `PaperLib.SkewLattice.greensD_sup`: Green's
  $\mathcal{D}$-relation is a congruence on every strongly distributive skew lattice.
- `PaperLib.SkewLattice.comm_of_isTop`: a strongly distributive skew lattice with a global
  maximum is commutative.
- `PaperLib.SkewLattice.isTopElem_of_greensD`, `PaperLib.SkewLattice.isTopElem_iff_greensD`,
  `PaperLib.SkewLattice.greensD_sandwichCone`: invariance of the top $\mathcal{D}$-class and
  $\mathcal{D}$-preservation of sandwiching.

## References

- Jonathan Leech, *Skew lattices in rings*, Algebra Universalis **26** (1989), no. 1, 48–72,
  doi:10.1007/bf01243872.
- Jonathan Leech, *Normal skew lattices*, Semigroup Forum **44** (1992), no. 1, 1–8,
  doi:10.1007/bf02574320.
- Jonathan Leech, *Recent developments in the theory of skew lattices*, Semigroup Forum **52**
  (1996), no. 1, 7–24, doi:10.1007/bf02574077.
- John M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995),
  ISBN 0-19-851194-9, doi:10.1093/oso/9780198511946.001.0001.
-/

public section

namespace PaperLib

universe u

/-! ### 1. Skew lattices and strongly distributive skew lattices -/

/-- A skew lattice is an algebra `(L, ⊓, ⊔)` with idempotent, associative meet `⊓` and join `⊔`
satisfying the four two-sided absorption identities. -/
class SkewLattice (L : Type*) where
  /-- Underlying `Max` structure. -/
  toMax : Max L := by infer_instance
  /-- Underlying `Min` structure. -/
  toMin : Min L := by infer_instance
  /-- Meet is idempotent. -/
  skew_inf_idem : ∀ x : L, @Min.min L toMin x x = x
  /-- Join is idempotent. -/
  skew_sup_idem : ∀ x : L, @Max.max L toMax x x = x
  /-- Meet is associative. -/
  skew_inf_assoc : ∀ x y z : L,
    @Min.min L toMin (@Min.min L toMin x y) z = @Min.min L toMin x (@Min.min L toMin y z)
  /-- Join is associative. -/
  skew_sup_assoc : ∀ x y z : L,
    @Max.max L toMax (@Max.max L toMax x y) z = @Max.max L toMax x (@Max.max L toMax y z)
  /-- Left meet-join absorption: `x ⊓ (x ⊔ y) = x`. -/
  skew_inf_sup_self_left : ∀ x y : L, @Min.min L toMin x (@Max.max L toMax x y) = x
  /-- Left join-meet absorption: `x ⊔ (x ⊓ y) = x`. -/
  skew_sup_inf_self_left : ∀ x y : L, @Max.max L toMax x (@Min.min L toMin x y) = x
  /-- Right meet-join absorption: `(x ⊓ y) ⊔ y = y`. -/
  skew_inf_sup_self_right : ∀ x y : L, @Max.max L toMax (@Min.min L toMin x y) y = y
  /-- Right join-meet absorption: `(x ⊔ y) ⊓ y = y`. -/
  skew_sup_inf_self_right : ∀ x y : L, @Min.min L toMin (@Max.max L toMax x y) y = y

/-- Underlying `Max` of a `SkewLattice` (scoped to `PaperLib`). -/
@[expose, instance_reducible] def SkewLattice.instMax
    {L : Type*} [h : SkewLattice L] : Max L :=
  h.toMax

scoped[PaperLib] attribute [instance 100] SkewLattice.instMax

/-- Underlying `Min` of a `SkewLattice` (scoped to `PaperLib`). -/
@[expose, instance_reducible] def SkewLattice.instMin
    {L : Type*} [h : SkewLattice L] : Min L :=
  h.toMin

scoped[PaperLib] attribute [instance 100] SkewLattice.instMin

/-- A strongly distributive skew lattice is a skew lattice satisfying both left and right
distributivity of `⊓` over `⊔`. -/
class StronglyDistributiveSkewLattice (L : Type*) extends SkewLattice L where
  /-- Right distributivity: `(x ⊔ y) ⊓ z = (x ⊓ z) ⊔ (y ⊓ z)`. -/
  skew_sup_inf_right : ∀ x y z : L,
    @Min.min L toMin (@Max.max L toMax x y) z =
      @Max.max L toMax (@Min.min L toMin x z) (@Min.min L toMin y z)
  /-- Left distributivity: `x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`. -/
  skew_inf_sup_left : ∀ x y z : L,
    @Min.min L toMin x (@Max.max L toMax y z) =
      @Max.max L toMax (@Min.min L toMin x y) (@Min.min L toMin x z)

namespace SkewLattice

section Basic
variable {L : Type*} [SkewLattice L]

@[simp, grind =] theorem inf_self (x : L) : x ⊓ x = x := SkewLattice.skew_inf_idem x

@[simp, grind =] theorem sup_self (x : L) : x ⊔ x = x := SkewLattice.skew_sup_idem x

@[simp, grind =] theorem inf_inf_self_right (x y : L) : (x ⊓ y) ⊓ y = x ⊓ y := by
  rw [skew_inf_assoc, inf_self]

@[simp, grind =] theorem inf_inf_self_left (x y : L) : x ⊓ (x ⊓ y) = x ⊓ y := by
  rw [← skew_inf_assoc, inf_self]

@[simp, grind =] theorem sup_sup_self_right (x y : L) : (x ⊔ y) ⊔ y = x ⊔ y := by
  rw [skew_sup_assoc, sup_self]

@[simp, grind =] theorem sup_sup_self_left (x y : L) : x ⊔ (x ⊔ y) = x ⊔ y := by
  rw [← skew_sup_assoc, sup_self]

/-- Dual absorption: `x ⊓ y = x` implies `x ⊔ y = y`. -/
theorem sup_eq_of_inf_eq_left {x y : L} (h : x ⊓ y = x) : x ⊔ y = y :=
  (congrArg (· ⊔ y) h.symm).trans (skew_inf_sup_self_right x y)

/-- Dual absorption: `x ⊓ y = y` implies `x ⊔ y = x`. -/
theorem sup_eq_of_inf_eq_right {x y : L} (h : x ⊓ y = y) : x ⊔ y = x :=
  (congrArg (x ⊔ ·) h.symm).trans (skew_sup_inf_self_left x y)

/-- Dual absorption: `x ⊔ y = x` implies `x ⊓ y = y`. -/
theorem inf_eq_of_sup_eq_left {x y : L} (h : x ⊔ y = x) : x ⊓ y = y :=
  (congrArg (· ⊓ y) h.symm).trans (skew_sup_inf_self_right x y)

/-- Dual absorption: `x ⊔ y = y` implies `x ⊓ y = x`. -/
theorem inf_eq_of_sup_eq_right {x y : L} (h : x ⊔ y = y) : x ⊓ y = x :=
  (congrArg (x ⊓ ·) h.symm).trans (skew_inf_sup_self_left x y)

/-- Equivalence between `x ⊓ y = x` and `x ⊔ y = y` in any skew lattice. -/
theorem inf_eq_left_iff_sup_eq_right {x y : L} : x ⊓ y = x ↔ x ⊔ y = y :=
  ⟨sup_eq_of_inf_eq_left, inf_eq_of_sup_eq_right⟩

/-- Equivalence between `x ⊓ y = y` and `x ⊔ y = x` in any skew lattice. -/
theorem inf_eq_right_iff_sup_eq_left {x y : L} : x ⊓ y = y ↔ x ⊔ y = x :=
  ⟨sup_eq_of_inf_eq_right, inf_eq_of_sup_eq_left⟩

/-- Duality between meet-equivalence and join-equivalence:
`(x ⊓ y = y ∧ y ⊓ x = x) ↔ (x ⊔ y = x ∧ y ⊔ x = y)`. -/
theorem inf_pair_iff_sup_pair {x y : L} :
    (x ⊓ y = y ∧ y ⊓ x = x) ↔ (x ⊔ y = x ∧ y ⊔ x = y) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨sup_eq_of_inf_eq_right h₁, sup_eq_of_inf_eq_right h₂⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨inf_eq_of_sup_eq_left h₁, inf_eq_of_sup_eq_left h₂⟩⟩

end Basic

/-! ### 2. Green's $\mathcal{D}$-relation, natural order, and Leech's theorem -/

/-- Green's $\mathcal{D}$-relation on a skew lattice: `x ⊓ y ⊓ x = x ∧ y ⊓ x ⊓ y = y`. -/
@[expose] def GreensD {L : Type*} [Min L] (x y : L) : Prop := x ⊓ y ⊓ x = x ∧ y ⊓ x ⊓ y = y

@[simp, grind =] theorem greensD_iff {L : Type*} [Min L] {x y : L} :
    GreensD x y ↔ x ⊓ y ⊓ x = x ∧ y ⊓ x ⊓ y = y := Iff.rfl

/-- Symmetry of Green's $\mathcal{D}$-relation. -/
theorem greensD_symm {L : Type*} [Min L] {x y : L} (h : GreensD x y) : GreensD y x := ⟨h.2, h.1⟩

/-- Reflexivity of Green's $\mathcal{D}$-relation on a skew lattice. -/
theorem greensD_refl {L : Type*} [SkewLattice L] (x : L) : GreensD x x := by
  refine ⟨?_, ?_⟩ <;> rw [inf_self, inf_self]

/-- In any skew lattice, `x ⊓ y` and `y ⊓ x` are $\mathcal{D}$-equivalent. -/
theorem greensD_inf_comm {L : Type*} [SkewLattice L] (x y : L) :
    GreensD (x ⊓ y) (y ⊓ x) := by
  refine ⟨?_, ?_⟩
  · calc (x ⊓ y) ⊓ (y ⊓ x) ⊓ (x ⊓ y)
        = (x ⊓ (y ⊓ y)) ⊓ (x ⊓ (x ⊓ y)) := by simp only [skew_inf_assoc]
      _ = (x ⊓ y) ⊓ (x ⊓ y) := by simp only [inf_self, inf_inf_self_left]
      _ = x ⊓ y := inf_self _
  · calc (y ⊓ x) ⊓ (x ⊓ y) ⊓ (y ⊓ x)
        = (y ⊓ (x ⊓ x)) ⊓ (y ⊓ (y ⊓ x)) := by simp only [skew_inf_assoc]
      _ = (y ⊓ x) ⊓ (y ⊓ x) := by simp only [inf_self, inf_inf_self_left]
      _ = y ⊓ x := inf_self _

/-- Characterization of `GreensD x y` in terms of `⊔`: `x ⊔ y ⊔ x = x ∧ y ⊔ x ⊔ y = y`. -/
theorem greensD_iff_sup {L : Type*} [SkewLattice L] {x y : L} :
    GreensD x y ↔ x ⊔ y ⊔ x = x ∧ y ⊔ x ⊔ y = y := by
  have half : ∀ {a b : L}, b ⊓ a ⊓ b = b → a ⊔ b ⊔ a = a := by
    intro a b hba
    have h2 : b ⊔ (a ⊓ b) = a ⊓ b :=
      sup_eq_of_inf_eq_left ((skew_inf_assoc b a b).symm.trans hba)
    have h3 : (a ⊔ b) ⊔ (a ⊓ b) = a := by
      rw [skew_sup_assoc, h2, skew_sup_inf_self_left]
    calc (a ⊔ b) ⊔ a = (a ⊔ b) ⊔ ((a ⊔ b) ⊔ (a ⊓ b)) := congrArg ((a ⊔ b) ⊔ ·) h3.symm
      _ = ((a ⊔ b) ⊔ (a ⊔ b)) ⊔ (a ⊓ b) := (skew_sup_assoc (a ⊔ b) (a ⊔ b) (a ⊓ b)).symm
      _ = (a ⊔ b) ⊔ (a ⊓ b) := by rw [sup_self]
      _ = a := h3
  have dual_half : ∀ {a b : L}, b ⊔ a ⊔ b = b → a ⊓ b ⊓ a = a := by
    intro a b hba
    have h2 : b ⊓ (a ⊔ b) = a ⊔ b :=
      inf_eq_of_sup_eq_left ((skew_sup_assoc b a b).symm.trans hba)
    have h3 : (a ⊓ b) ⊓ (a ⊔ b) = a := by
      rw [skew_inf_assoc, h2, skew_inf_sup_self_left]
    calc (a ⊓ b) ⊓ a = (a ⊓ b) ⊓ ((a ⊓ b) ⊓ (a ⊔ b)) := congrArg ((a ⊓ b) ⊓ ·) h3.symm
      _ = ((a ⊓ b) ⊓ (a ⊓ b)) ⊓ (a ⊔ b) := (skew_inf_assoc (a ⊓ b) (a ⊓ b) (a ⊔ b)).symm
      _ = (a ⊓ b) ⊓ (a ⊔ b) := by rw [inf_self]
      _ = a := h3
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨half h₂, half h₁⟩,
         fun ⟨h₁, h₂⟩ ↦ ⟨dual_half h₂, dual_half h₁⟩⟩

/-- In any skew lattice, `x ⊔ y` and `y ⊔ x` are $\mathcal{D}$-equivalent. -/
theorem greensD_sup_comm {L : Type*} [SkewLattice L] (x y : L) :
    GreensD (x ⊔ y) (y ⊔ x) := by
  refine greensD_iff_sup.mpr ⟨?_, ?_⟩
  · calc (x ⊔ y) ⊔ (y ⊔ x) ⊔ (x ⊔ y)
        = (x ⊔ (y ⊔ y)) ⊔ (x ⊔ (x ⊔ y)) := by simp only [skew_sup_assoc]
      _ = (x ⊔ y) ⊔ (x ⊔ y) := by simp only [sup_self, sup_sup_self_left]
      _ = x ⊔ y := sup_self _
  · calc (y ⊔ x) ⊔ (x ⊔ y) ⊔ (y ⊔ x)
        = (y ⊔ (x ⊔ x)) ⊔ (y ⊔ (y ⊔ x)) := by simp only [skew_sup_assoc]
      _ = (y ⊔ x) ⊔ (y ⊔ x) := by simp only [sup_self, sup_sup_self_left]
      _ = y ⊔ x := sup_self _

/-- Natural partial order on a skew lattice: `x ≤ y ↔ x ⊓ y = x ∧ y ⊓ x = x`. -/
@[expose] def NatLE {L : Type*} [Min L] (x y : L) : Prop := x ⊓ y = x ∧ y ⊓ x = x

@[simp, grind =] theorem natLE_iff {L : Type*} [Min L] {x y : L} :
    NatLE x y ↔ x ⊓ y = x ∧ y ⊓ x = x := Iff.rfl

/-- Equivalent join characterization of `NatLE`: `x ≤ y ↔ x ⊔ y = y ∧ y ⊔ x = y`. -/
theorem natLE_iff_sup {L : Type*} [SkewLattice L] {x y : L} :
    NatLE x y ↔ x ⊔ y = y ∧ y ⊔ x = y :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨sup_eq_of_inf_eq_left h₁, sup_eq_of_inf_eq_right h₂⟩,
   fun ⟨h₁, h₂⟩ ↦ ⟨inf_eq_of_sup_eq_right h₁, inf_eq_of_sup_eq_left h₂⟩⟩

/-- Reflexivity of `NatLE`. -/
theorem NatLE.refl {L : Type*} [SkewLattice L] (x : L) : NatLE x x := ⟨inf_self x, inf_self x⟩

/-- Transitivity of `NatLE`. -/
theorem NatLE.trans {L : Type*} [SkewLattice L] {x y z : L}
    (hxy : NatLE x y) (hyz : NatLE y z) : NatLE x z :=
  ⟨by rw [← hxy.1, skew_inf_assoc, hyz.1], by rw [← hxy.2, ← skew_inf_assoc, hyz.2]⟩

/-- Antisymmetry of `NatLE`. -/
theorem NatLE.antisymm {L : Type*} [Min L] {x y : L}
    (hxy : NatLE x y) (hyx : NatLE y x) : x = y := hxy.1.symm.trans hyx.2

/-- Construct a `PartialOrder L` from the natural partial order `NatLE` on a skew lattice. -/
@[expose, reducible]
def toPartialOrder (L : Type*) [SkewLattice L] : PartialOrder L where
  le := NatLE
  le_refl := NatLE.refl
  le_trans _ _ _ := NatLE.trans
  le_antisymm _ _ := NatLE.antisymm

/-- The principal cone $a_\downarrow = \{x \in L \mid x \le a\}$ of an element `a` in a skew
lattice. -/
abbrev PrincipalCone {L : Type*} [Min L] (a : L) : Type _ := {x : L // NatLE x a}

/-- Two commuting elements that are $\mathcal{D}$-equivalent are equal. -/
theorem eq_of_greensD_of_comm {L : Type*} [SkewLattice L] {x y : L}
    (hd : GreensD x y) (hcomm : x ⊓ y = y ⊓ x) : x = y := by
  calc x = (x ⊓ y) ⊓ x := hd.1.symm
    _ = (y ⊓ x) ⊓ x := congrArg (· ⊓ x) hcomm
    _ = y ⊓ (x ⊓ x) := skew_inf_assoc y x x
    _ = y ⊓ x := congrArg (y ⊓ ·) (inf_self x)
    _ = y ⊓ (y ⊓ x) := (inf_inf_self_left y x).symm
    _ = y ⊓ (x ⊓ y) := congrArg (y ⊓ ·) hcomm.symm
    _ = (y ⊓ x) ⊓ y := (skew_inf_assoc y x y).symm
    _ = y := hd.2

section StrongDistrib
variable {L : Type*} [StronglyDistributiveSkewLattice L]

open StronglyDistributiveSkewLattice (skew_sup_inf_right skew_inf_sup_left)

private structure DualSkew (M : Type*) where
  of :: val : M

private instance DualSkew.instStronglyDistributiveSkewLattice (M : Type*)
    [StronglyDistributiveSkewLattice M] : StronglyDistributiveSkewLattice (DualSkew M) where
  toMin := ⟨fun a b ↦ ⟨b.val ⊓ a.val⟩⟩
  toMax := ⟨fun a b ↦ ⟨b.val ⊔ a.val⟩⟩
  skew_inf_idem a := congrArg DualSkew.of (inf_self a.val)
  skew_sup_idem a := congrArg DualSkew.of (sup_self a.val)
  skew_inf_assoc a b c := congrArg DualSkew.of (skew_inf_assoc c.val b.val a.val).symm
  skew_sup_assoc a b c := congrArg DualSkew.of (skew_sup_assoc c.val b.val a.val).symm
  skew_inf_sup_self_left a b := congrArg DualSkew.of (skew_sup_inf_self_right b.val a.val)
  skew_sup_inf_self_left a b := congrArg DualSkew.of (skew_inf_sup_self_right b.val a.val)
  skew_inf_sup_self_right a b := congrArg DualSkew.of (skew_sup_inf_self_left b.val a.val)
  skew_sup_inf_self_right a b := congrArg DualSkew.of (skew_inf_sup_self_left b.val a.val)
  skew_sup_inf_right a b c := congrArg DualSkew.of (skew_inf_sup_left c.val b.val a.val)
  skew_inf_sup_left a b c := congrArg DualSkew.of (skew_sup_inf_right c.val b.val a.val)

/-- Left multiplication preserves Green's $\mathcal{D}$-relation in a strongly distributive skew
lattice. -/
theorem greensD_inf_left (w : L) {x y : L} (h : GreensD x y) : GreensD (w ⊓ x) (w ⊓ y) := by
  obtain ⟨h₁, h₂⟩ := greensD_iff_sup.mp h
  refine greensD_iff_sup.mpr ⟨?_, ?_⟩
  · rw [skew_sup_assoc, ← skew_inf_sup_left, ← skew_inf_sup_left, ← skew_sup_assoc, h₁]
  · rw [skew_sup_assoc, ← skew_inf_sup_left, ← skew_inf_sup_left, ← skew_sup_assoc, h₂]

/-- Right multiplication preserves Green's $\mathcal{D}$-relation in a strongly distributive skew
lattice. -/
theorem greensD_inf_right {x y : L} (h : GreensD x y) (z : L) : GreensD (x ⊓ z) (y ⊓ z) := by
  obtain ⟨h₁, h₂⟩ := greensD_iff_sup.mp h
  refine greensD_iff_sup.mpr ⟨?_, ?_⟩
  · rw [← skew_sup_inf_right, ← skew_sup_inf_right, h₁]
  · rw [← skew_sup_inf_right, ← skew_sup_inf_right, h₂]

private lemma natLE_sandwich_left (w x y z : L) :
    NatLE (w ⊓ x ⊓ y ⊓ z) (w ⊓ y ⊓ z) := by
  have hsup : (w ⊓ x ⊓ y ⊓ z) ⊔ (w ⊓ y ⊓ z) = w ⊓ y ⊓ z := by
    calc (w ⊓ x ⊓ y ⊓ z) ⊔ (w ⊓ y ⊓ z)
        = (((w ⊓ x) ⊓ y) ⊔ (w ⊓ y)) ⊓ z := (skew_sup_inf_right ((w ⊓ x) ⊓ y) (w ⊓ y) z).symm
      _ = ((w ⊓ (x ⊓ y)) ⊔ (w ⊓ y)) ⊓ z := by rw [skew_inf_assoc w x y]
      _ = (w ⊓ ((x ⊓ y) ⊔ y)) ⊓ z := by rw [← skew_inf_sup_left w (x ⊓ y) y]
      _ = w ⊓ y ⊓ z := by rw [skew_inf_sup_self_right x y]
  have hsup_left : (w ⊓ y ⊓ z) ⊔ (w ⊓ x ⊓ y ⊓ z) = w ⊓ y ⊓ z := by
    calc (w ⊓ y ⊓ z) ⊔ (w ⊓ x ⊓ y ⊓ z)
        = ((w ⊓ y) ⊔ ((w ⊓ x) ⊓ y)) ⊓ z := (skew_sup_inf_right (w ⊓ y) ((w ⊓ x) ⊓ y) z).symm
      _ = ((w ⊔ (w ⊓ x)) ⊓ y) ⊓ z := by rw [← skew_sup_inf_right w (w ⊓ x) y]
      _ = w ⊓ y ⊓ z := by rw [skew_sup_inf_self_left w x]
  exact ⟨inf_eq_of_sup_eq_right hsup, inf_eq_of_sup_eq_left hsup_left⟩

private lemma natLE_sandwich_right (w x y z : L) :
    NatLE (w ⊓ x ⊓ y ⊓ z) (w ⊓ x ⊓ z) := by
  have h := natLE_sandwich_left (DualSkew.of z) (DualSkew.of y) (DualSkew.of x) (DualSkew.of w)
  have h1 : (w ⊓ x ⊓ y ⊓ z) ⊓ (w ⊓ x ⊓ z) = w ⊓ x ⊓ y ⊓ z := by
    have hv := congrArg DualSkew.val h.2
    dsimp [Min.min] at hv
    simpa only [skew_inf_assoc] using hv
  have h2 : (w ⊓ x ⊓ z) ⊓ (w ⊓ x ⊓ y ⊓ z) = w ⊓ x ⊓ y ⊓ z := by
    have hv := congrArg DualSkew.val h.1
    dsimp [Min.min] at hv
    simpa only [skew_inf_assoc] using hv
  exact ⟨h1, h2⟩

/-- Leech's local commutativity on principal cones: if `x ≤ a` and `y ≤ a` in the natural order
of a strongly distributive skew lattice, then `x ⊓ y = y ⊓ x`. -/
theorem inf_comm_of_natLE {a x y : L} (hx : NatLE x a) (hy : NatLE y a) :
    x ⊓ y = y ⊓ x := by
  have hxy_y : NatLE (x ⊓ y) y := by
    have h1 := natLE_sandwich_left a x y a
    have hxeq : a ⊓ x ⊓ y ⊓ a = x ⊓ y := by rw [hx.2, skew_inf_assoc x y a, hy.1]
    have hyeq : a ⊓ y ⊓ a = y := by rw [hy.2, hy.1]
    rwa [hxeq, hyeq] at h1
  have hxy_x : NatLE (x ⊓ y) x := by
    have h1 := natLE_sandwich_right a x y a
    have hxeq : a ⊓ x ⊓ y ⊓ a = x ⊓ y := by rw [hx.2, skew_inf_assoc x y a, hy.1]
    have hxeq2 : a ⊓ x ⊓ a = x := by rw [hx.2, hx.1]
    rwa [hxeq, hxeq2] at h1
  have hyx_x : NatLE (y ⊓ x) x := by
    have h1 := natLE_sandwich_left a y x a
    have hyeq : a ⊓ y ⊓ x ⊓ a = y ⊓ x := by rw [hy.2, skew_inf_assoc y x a, hx.1]
    have hxeq : a ⊓ x ⊓ a = x := by rw [hx.2, hx.1]
    rwa [hyeq, hxeq] at h1
  have hyx_y : NatLE (y ⊓ x) y := by
    have h1 := natLE_sandwich_right a y x a
    have hyeq : a ⊓ y ⊓ x ⊓ a = y ⊓ x := by rw [hy.2, skew_inf_assoc y x a, hx.1]
    have hyeq2 : a ⊓ y ⊓ a = y := by rw [hy.2, hy.1]
    rwa [hyeq, hyeq2] at h1
  have hle1 : NatLE (x ⊓ y) (y ⊓ x) := by
    refine ⟨?_, ?_⟩
    · calc (x ⊓ y) ⊓ (y ⊓ x) = ((x ⊓ y) ⊓ y) ⊓ x := (skew_inf_assoc (x ⊓ y) y x).symm
        _ = (x ⊓ y) ⊓ x := congrArg (· ⊓ x) hxy_y.1
        _ = x ⊓ y := hxy_x.1
    · calc (y ⊓ x) ⊓ (x ⊓ y) = y ⊓ (x ⊓ (x ⊓ y)) := skew_inf_assoc y x (x ⊓ y)
        _ = y ⊓ (x ⊓ y) := congrArg (y ⊓ ·) hxy_x.2
        _ = x ⊓ y := hxy_y.2
  have hle2 : NatLE (y ⊓ x) (x ⊓ y) := by
    refine ⟨?_, ?_⟩
    · calc (y ⊓ x) ⊓ (x ⊓ y) = ((y ⊓ x) ⊓ x) ⊓ y := (skew_inf_assoc (y ⊓ x) x y).symm
        _ = (y ⊓ x) ⊓ y := congrArg (· ⊓ y) hyx_x.1
        _ = y ⊓ x := hyx_y.1
    · calc (x ⊓ y) ⊓ (y ⊓ x) = x ⊓ (y ⊓ (y ⊓ x)) := skew_inf_assoc x y (y ⊓ x)
        _ = x ⊓ (y ⊓ x) := congrArg (x ⊓ ·) hyx_y.2
        _ = y ⊓ x := hyx_x.2
  exact NatLE.antisymm hle1 hle2

/-- Dual local commutativity of `⊔` on principal cones in a strongly distributive skew lattice. -/
theorem sup_comm_of_natLE {a x y : L} (hx : NatLE x a) (hy : NatLE y a) :
    x ⊔ y = y ⊔ x := by
  have h := inf_comm_of_natLE hx hy
  have hxy_y : NatLE (x ⊓ y) y := by
    have h1 := natLE_sandwich_left a x y a
    have hxeq : a ⊓ x ⊓ y ⊓ a = x ⊓ y := by rw [hx.2, skew_inf_assoc x y a, hy.1]
    have hyeq : a ⊓ y ⊓ a = y := by rw [hy.2, hy.1]
    rwa [hxeq, hyeq] at h1
  have hyx_x : NatLE (y ⊓ x) x := by
    have h1 := natLE_sandwich_left a y x a
    have hyeq : a ⊓ y ⊓ x ⊓ a = y ⊓ x := by rw [hy.2, skew_inf_assoc y x a, hx.1]
    have hxeq : a ⊓ x ⊓ a = x := by rw [hx.2, hx.1]
    rwa [hyeq, hxeq] at h1
  have hx_le_xy : NatLE x (x ⊔ y) := by
    refine ⟨skew_inf_sup_self_left x y, ?_⟩
    rw [skew_sup_inf_right, inf_self, (natLE_iff_sup.mp hyx_x).2]
  have hy_le_xy : NatLE y (x ⊔ y) := by
    refine ⟨?_, skew_sup_inf_self_right x y⟩
    rw [skew_inf_sup_left, inf_self, ← h, skew_inf_sup_self_right x y]
  have hx_le_yx : NatLE x (y ⊔ x) := by
    refine ⟨?_, skew_sup_inf_self_right y x⟩
    rw [skew_inf_sup_left, inf_self, h, skew_inf_sup_self_right y x]
  have hy_le_yx : NatLE y (y ⊔ x) := by
    refine ⟨skew_inf_sup_self_left y x, ?_⟩
    rw [skew_sup_inf_right, inf_self, (natLE_iff_sup.mp hxy_y).2]
  have hle1 : NatLE (y ⊔ x) (x ⊔ y) :=
    ⟨by rw [skew_sup_inf_right, hy_le_xy.1, hx_le_xy.1],
     by rw [skew_inf_sup_left, hx_le_xy.2, hy_le_xy.2]⟩
  have hle2 : NatLE (x ⊔ y) (y ⊔ x) :=
    ⟨by rw [skew_sup_inf_right, hx_le_yx.1, hy_le_yx.1],
     by rw [skew_inf_sup_left, hy_le_yx.2, hx_le_yx.2]⟩
  exact NatLE.antisymm hle2 hle1

/-- Every strongly distributive skew lattice is a normal band under `⊓`:
`w ⊓ x ⊓ y ⊓ z = w ⊓ y ⊓ x ⊓ z`. -/
theorem normal_band_inf (w x y z : L) : w ⊓ x ⊓ y ⊓ z = w ⊓ y ⊓ x ⊓ z := by
  have hu : NatLE (w ⊓ x ⊓ y ⊓ z) (w ⊓ y ⊓ z) := natLE_sandwich_left w x y z
  have hv : NatLE (w ⊓ y ⊓ x ⊓ z) (w ⊓ y ⊓ z) := natLE_sandwich_right w y x z
  have huv_comm : (w ⊓ x ⊓ y ⊓ z) ⊓ (w ⊓ y ⊓ x ⊓ z) = (w ⊓ y ⊓ x ⊓ z) ⊓ (w ⊓ x ⊓ y ⊓ z) :=
    inf_comm_of_natLE hu hv
  have hd : GreensD (w ⊓ x ⊓ y ⊓ z) (w ⊓ y ⊓ x ⊓ z) := by
    have h1 := greensD_inf_left w (greensD_inf_comm x y)
    have h2 := greensD_inf_right h1 z
    simpa only [skew_inf_assoc] using h2
  exact eq_of_greensD_of_comm hd huv_comm

/-- Transitivity of Green's $\mathcal{D}$-relation on a strongly distributive skew lattice. -/
theorem greensD_trans {x y z : L} (hxy : GreensD x y) (hyz : GreensD y z) : GreensD x z := by
  refine ⟨?_, ?_⟩
  · calc (x ⊓ z) ⊓ x = ((x ⊓ y ⊓ x) ⊓ z) ⊓ x := by rw [hxy.1]
      _ = ((x ⊓ y) ⊓ x ⊓ z) ⊓ x := rfl
      _ = ((x ⊓ y) ⊓ z ⊓ x) ⊓ x := by rw [normal_band_inf (x ⊓ y) x z x]
      _ = ((x ⊓ y) ⊓ z) ⊓ (x ⊓ x) := skew_inf_assoc ((x ⊓ y) ⊓ z) x x
      _ = ((x ⊓ y) ⊓ z) ⊓ x := by rw [inf_self x]
      _ = ((x ⊓ y) ⊓ (z ⊓ y ⊓ z)) ⊓ x := congrArg (fun u ↦ ((x ⊓ y) ⊓ u) ⊓ x) hyz.2.symm
      _ = (x ⊓ y) ⊓ ((z ⊓ y ⊓ z) ⊓ x) := skew_inf_assoc (x ⊓ y) (z ⊓ y ⊓ z) x
      _ = (x ⊓ y) ⊓ ((z ⊓ z ⊓ y) ⊓ x) := by rw [normal_band_inf z y z x]
      _ = (x ⊓ y) ⊓ ((z ⊓ y) ⊓ x) := by rw [inf_self z]
      _ = (((x ⊓ y) ⊓ z) ⊓ y) ⊓ x := by simp only [skew_inf_assoc]
      _ = ((x ⊓ (y ⊓ z ⊓ y)) ⊓ x) := by simp only [skew_inf_assoc]
      _ = (x ⊓ y) ⊓ x := by rw [hyz.1]
      _ = x := hxy.1
  · calc (z ⊓ x) ⊓ z = ((z ⊓ y ⊓ z) ⊓ x) ⊓ z := by rw [hyz.2]
      _ = ((z ⊓ y) ⊓ x ⊓ z) ⊓ z := by rw [normal_band_inf (z ⊓ y) z x z]
      _ = ((z ⊓ y) ⊓ x) ⊓ (z ⊓ z) := skew_inf_assoc ((z ⊓ y) ⊓ x) z z
      _ = ((z ⊓ y) ⊓ x) ⊓ z := by rw [inf_self z]
      _ = ((z ⊓ y) ⊓ (x ⊓ y ⊓ x)) ⊓ z := congrArg (fun u ↦ ((z ⊓ y) ⊓ u) ⊓ z) hxy.1.symm
      _ = (z ⊓ y) ⊓ ((x ⊓ y ⊓ x) ⊓ z) := skew_inf_assoc (z ⊓ y) (x ⊓ y ⊓ x) z
      _ = (z ⊓ y) ⊓ ((x ⊓ x ⊓ y) ⊓ z) := by rw [normal_band_inf x y x z]
      _ = (z ⊓ y) ⊓ ((x ⊓ y) ⊓ z) := by rw [inf_self x]
      _ = (((z ⊓ y) ⊓ x) ⊓ y) ⊓ z := by simp only [skew_inf_assoc]
      _ = ((z ⊓ (y ⊓ x ⊓ y)) ⊓ z) := by simp only [skew_inf_assoc]
      _ = (z ⊓ y) ⊓ z := by rw [hxy.2]
      _ = z := hyz.2

/-- Green's $\mathcal{D}$-relation is a congruence for `⊓` on a strongly distributive skew
lattice. -/
theorem greensD_inf {x₁ x₂ y₁ y₂ : L} (hx : GreensD x₁ x₂) (hy : GreensD y₁ y₂) :
    GreensD (x₁ ⊓ y₁) (x₂ ⊓ y₂) :=
  greensD_trans (greensD_inf_right hx y₁) (greensD_inf_left x₂ hy)

/-- Left join preserves Green's $\mathcal{D}$-relation in a strongly distributive skew lattice. -/
theorem greensD_sup_left (w : L) {x y : L} (h : GreensD x y) : GreensD (w ⊔ x) (w ⊔ y) := by
  have half : ∀ {a b : L}, a ⊓ b ⊓ a = a → (w ⊔ a) ⊓ (w ⊔ b) ⊓ (w ⊔ a) = w ⊔ a := by
    intro a b hab
    have habsorb : (w ⊔ (a ⊓ w)) ⊔ a = w ⊔ a := by
      calc (w ⊔ (a ⊓ w)) ⊔ a
          = ((w ⊓ w) ⊔ (a ⊓ w)) ⊔ a := by rw [inf_self]
        _ = ((w ⊔ a) ⊓ w) ⊔ ((w ⊔ a) ⊓ a) := by
          rw [← skew_sup_inf_right w a w, skew_sup_inf_self_right w a]
        _ = (w ⊔ a) ⊓ (w ⊔ a) := (skew_inf_sup_left (w ⊔ a) w a).symm
        _ = w ⊔ a := inf_self (w ⊔ a)
    calc ((w ⊔ a) ⊓ (w ⊔ b)) ⊓ (w ⊔ a)
        = ((w ⊓ (w ⊔ b)) ⊔ (a ⊓ (w ⊔ b))) ⊓ (w ⊔ a) :=
          congrArg (· ⊓ (w ⊔ a)) (skew_sup_inf_right w a (w ⊔ b))
      _ = (w ⊔ ((a ⊓ w) ⊔ (a ⊓ b))) ⊓ (w ⊔ a) := by
        rw [skew_inf_sup_self_left w b, skew_inf_sup_left a w b]
      _ = (w ⊓ (w ⊔ a)) ⊔ (((a ⊓ w) ⊔ (a ⊓ b)) ⊓ (w ⊔ a)) :=
        skew_sup_inf_right w ((a ⊓ w) ⊔ (a ⊓ b)) (w ⊔ a)
      _ = w ⊔ (((a ⊓ w) ⊓ (w ⊔ a)) ⊔ ((a ⊓ b) ⊓ (w ⊔ a))) := by
        rw [skew_inf_sup_self_left w a, skew_sup_inf_right (a ⊓ w) (a ⊓ b) (w ⊔ a)]
      _ = w ⊔ ((a ⊓ (w ⊓ (w ⊔ a))) ⊔ (((a ⊓ b) ⊓ w) ⊔ ((a ⊓ b) ⊓ a))) := by
        rw [skew_inf_assoc a w (w ⊔ a), skew_inf_sup_left (a ⊓ b) w a]
      _ = w ⊔ ((a ⊓ w) ⊔ (((a ⊓ b) ⊓ w) ⊔ a)) := by
        rw [skew_inf_sup_self_left w a, hab]
      _ = (w ⊔ (a ⊓ w)) ⊔ (((a ⊓ b) ⊓ w) ⊔ a) :=
        (skew_sup_assoc w (a ⊓ w) (((a ⊓ b) ⊓ w) ⊔ a)).symm
      _ = ((w ⊔ (a ⊓ w)) ⊔ ((a ⊓ b) ⊓ w)) ⊔ a :=
        (skew_sup_assoc (w ⊔ (a ⊓ w)) ((a ⊓ b) ⊓ w) a).symm
      _ = (w ⊔ ((a ⊓ w) ⊔ ((a ⊓ b) ⊓ w))) ⊔ a :=
        congrArg (· ⊔ a) (skew_sup_assoc w (a ⊓ w) ((a ⊓ b) ⊓ w))
      _ = (w ⊔ ((a ⊔ (a ⊓ b)) ⊓ w)) ⊔ a :=
        congrArg (fun u ↦ (w ⊔ u) ⊔ a) (skew_sup_inf_right a (a ⊓ b) w).symm
      _ = (w ⊔ (a ⊓ w)) ⊔ a := by rw [skew_sup_inf_self_left a b]
      _ = w ⊔ a := habsorb
  exact ⟨half h.1, half h.2⟩

/-- Right join preserves Green's $\mathcal{D}$-relation in a strongly distributive skew lattice. -/
theorem greensD_sup_right {x y : L} (h : GreensD x y) (z : L) : GreensD (x ⊔ z) (y ⊔ z) := by
  have hd : GreensD (DualSkew.of x) (DualSkew.of y) := by
    refine ⟨congrArg DualSkew.of ?_, congrArg DualSkew.of ?_⟩
    · change x ⊓ (y ⊓ x) = x; rw [← skew_inf_assoc, h.1]
    · change y ⊓ (x ⊓ y) = y; rw [← skew_inf_assoc, h.2]
  have hres := greensD_sup_left (DualSkew.of z) hd
  have h1 := congrArg DualSkew.val hres.1
  have h2 := congrArg DualSkew.val hres.2
  dsimp [Min.min, Max.max] at h1 h2
  exact ⟨(skew_inf_assoc _ _ _).trans h1, (skew_inf_assoc _ _ _).trans h2⟩

/-- Green's $\mathcal{D}$-relation is a congruence for `⊔` on a strongly distributive skew
lattice. -/
theorem greensD_sup {x₁ x₂ y₁ y₂ : L} (hx : GreensD x₁ x₂) (hy : GreensD y₁ y₂) :
    GreensD (x₁ ⊔ y₁) (x₂ ⊔ y₂) :=
  greensD_trans (greensD_sup_right hx y₁) (greensD_sup_left x₂ hy)

end StrongDistrib

/-- Green's $\mathcal{D}$-setoid on a strongly distributive skew lattice. -/
@[expose] def greensDSetoid (L : Type*) [StronglyDistributiveSkewLattice L] : Setoid L where
  r := GreensD
  iseqv := ⟨greensD_refl, greensD_symm, greensD_trans⟩

/-- The commutative distributive lattice quotient $L / \mathcal{D}$ of a strongly distributive
skew lattice `L`. -/
@[expose] def Quotient (L : Type*) [StronglyDistributiveSkewLattice L] : Type _ :=
  _root_.Quotient (greensDSetoid L)

/-- Canonical quotient projection $L \twoheadrightarrow L / \mathcal{D}$. -/
@[expose] def proj {L : Type*} [StronglyDistributiveSkewLattice L] (x : L) : Quotient L :=
  _root_.Quotient.mk (greensDSetoid L) x

@[simp, grind =] theorem proj_eq_iff {L : Type*} [StronglyDistributiveSkewLattice L] {x y : L} :
    proj x = proj y ↔ GreensD x y :=
  _root_.Quotient.eq (r := greensDSetoid L)

theorem proj_surjective (L : Type*) [StronglyDistributiveSkewLattice L] :
    Function.Surjective (proj (L := L)) := _root_.Quotient.mk_surjective

/-- Induction principle on `SkewLattice.Quotient L` along `proj`. -/
theorem Quotient.ind {L : Type*} [StronglyDistributiveSkewLattice L]
    {motive : Quotient L → Prop} (h : ∀ x : L, motive (proj x))
    (q : Quotient L) : motive q := _root_.Quotient.ind h q

/-- Binary induction principle on `SkewLattice.Quotient L` along `proj`. -/
theorem Quotient.ind₂ {L : Type*} [StronglyDistributiveSkewLattice L]
    {motive : Quotient L → Quotient L → Prop}
    (h : ∀ x y : L, motive (proj x) (proj y)) (q₁ q₂ : Quotient L) : motive q₁ q₂ :=
  _root_.Quotient.ind₂ h q₁ q₂

section StrongDistrib
open StronglyDistributiveSkewLattice
variable {L : Type*} [StronglyDistributiveSkewLattice L]

/-- The commutative shadow $L / \mathcal{D}$ carries a canonical `DistribLattice` structure. -/
instance Quotient.instDistribLattice : DistribLattice (Quotient L) where
  inf q₁ q₂ := _root_.Quotient.liftOn₂ q₁ q₂ (fun x y ↦ proj (x ⊓ y))
    (fun _ _ _ _ hx hy ↦ proj_eq_iff.mpr (greensD_inf hx hy))
  sup q₁ q₂ := _root_.Quotient.liftOn₂ q₁ q₂ (fun x y ↦ proj (x ⊔ y))
    (fun _ _ _ _ hx hy ↦ proj_eq_iff.mpr (greensD_sup hx hy))
  le q₁ q₂ := _root_.Quotient.liftOn₂ q₁ q₂ (fun x y ↦ GreensD (x ⊓ y) x)
    (fun x₁ x₂ y₁ y₂ hx hy ↦ propext ⟨fun h ↦ greensD_trans (greensD_symm (greensD_inf hx hy))
      (greensD_trans h hx), fun h ↦ greensD_trans (greensD_inf hx hy)
      (greensD_trans h (greensD_symm hx))⟩)
  le_refl q := by
    induction q using Quotient.ind with
    | h x => change GreensD (x ⊓ x) x; rw [inf_self]; exact greensD_refl x
  le_trans q₁ q₂ q₃ := by
    induction q₁, q₂ using Quotient.ind₂ with
    | h x y =>
      induction q₃ using Quotient.ind with
      | h z =>
        intro hxy hyz
        have h1 : GreensD ((x ⊓ y) ⊓ z) (x ⊓ z) := greensD_inf_right hxy z
        have h2 : GreensD (x ⊓ (y ⊓ z)) (x ⊓ y) := greensD_inf_left x hyz
        rw [skew_inf_assoc] at h1
        exact greensD_trans (greensD_symm h1) (greensD_trans h2 hxy)
  le_antisymm q₁ q₂ := by
    induction q₁, q₂ using Quotient.ind₂ with
    | h x y =>
      intro hxy hyx
      exact proj_eq_iff.mpr (greensD_trans (greensD_symm hxy)
        (greensD_trans (greensD_inf_comm x y) hyx))
  inf_le_left q₁ q₂ := by
    induction q₁, q₂ using Quotient.ind₂ with
    | h x y =>
      change GreensD ((x ⊓ y) ⊓ x) (x ⊓ y)
      refine ⟨?_, ?_⟩
      · calc ((x ⊓ y) ⊓ x) ⊓ (x ⊓ y) ⊓ ((x ⊓ y) ⊓ x)
            = ((x ⊓ y) ⊓ (x ⊓ (x ⊓ y))) ⊓ ((x ⊓ y) ⊓ x) := by rw [skew_inf_assoc (x ⊓ y) x]
          _ = ((x ⊓ y) ⊓ (x ⊓ y)) ⊓ ((x ⊓ y) ⊓ x) := by rw [inf_inf_self_left]
          _ = (x ⊓ y) ⊓ ((x ⊓ y) ⊓ x) := by rw [inf_self]
          _ = ((x ⊓ y) ⊓ (x ⊓ y)) ⊓ x := (skew_inf_assoc (x ⊓ y) (x ⊓ y) x).symm
          _ = (x ⊓ y) ⊓ x := by rw [inf_self]
      · calc (x ⊓ y) ⊓ ((x ⊓ y) ⊓ x) ⊓ (x ⊓ y)
            = (((x ⊓ y) ⊓ (x ⊓ y)) ⊓ x) ⊓ (x ⊓ y) := by rw [← skew_inf_assoc (x ⊓ y) (x ⊓ y) x]
          _ = ((x ⊓ y) ⊓ x) ⊓ (x ⊓ y) := by rw [inf_self]
          _ = (x ⊓ y) ⊓ (x ⊓ (x ⊓ y)) := skew_inf_assoc (x ⊓ y) x (x ⊓ y)
          _ = (x ⊓ y) ⊓ (x ⊓ y) := by rw [inf_inf_self_left]
          _ = x ⊓ y := inf_self _
  inf_le_right q₁ q₂ := by
    induction q₁, q₂ using Quotient.ind₂ with
    | h x y =>
      change GreensD ((x ⊓ y) ⊓ y) (x ⊓ y)
      rw [inf_inf_self_right]
      exact greensD_refl _
  le_inf q₁ q₂ q₃ := by
    induction q₁, q₂ using Quotient.ind₂ with
    | h x y =>
      induction q₃ using Quotient.ind with
      | h z =>
        intro hxy hxz
        change GreensD (x ⊓ (y ⊓ z)) x
        rw [← skew_inf_assoc]
        exact greensD_trans (greensD_inf_right hxy z) hxz
  le_sup_left q₁ q₂ := by
    induction q₁, q₂ using Quotient.ind₂ with
    | h x y =>
      change GreensD (x ⊓ (x ⊔ y)) x
      rw [skew_inf_sup_self_left]
      exact greensD_refl _
  le_sup_right q₁ q₂ := by
    induction q₁, q₂ using Quotient.ind₂ with
    | h x y =>
      change GreensD (y ⊓ (x ⊔ y)) y
      have h := greensD_inf_comm y (x ⊔ y)
      rwa [skew_sup_inf_self_right] at h
  sup_le q₁ q₂ q₃ := by
    induction q₁, q₂ using Quotient.ind₂ with
    | h x y =>
      induction q₃ using Quotient.ind with
      | h z =>
        intro hxz hyz
        change GreensD ((x ⊔ y) ⊓ z) (x ⊔ y)
        rw [skew_sup_inf_right]
        exact greensD_sup hxz hyz
  le_sup_inf q₁ q₂ q₃ := by
    induction q₁, q₂ using Quotient.ind₂ with
    | h x y =>
      induction q₃ using Quotient.ind with
      | h z =>
        have h1 : proj (x ⊔ (y ⊓ x)) = proj x :=
          (proj_eq_iff.mpr (greensD_sup_left x (greensD_inf_comm y x))).trans
            (congrArg proj (skew_sup_inf_self_left x y))
        have hd : proj ((x ⊔ y) ⊓ (x ⊔ z)) = proj (x ⊔ (y ⊓ z)) := by
          rw [skew_sup_inf_right, skew_inf_sup_left, skew_inf_sup_left, inf_self]
          calc proj ((x ⊔ (x ⊓ z)) ⊔ ((y ⊓ x) ⊔ (y ⊓ z)))
              = proj (x ⊔ ((y ⊓ x) ⊔ (y ⊓ z))) := by rw [skew_sup_inf_self_left]
            _ = proj ((x ⊔ (y ⊓ x)) ⊔ (y ⊓ z)) := by rw [← skew_sup_assoc]
            _ = proj (x ⊔ (y ⊓ z)) :=
              proj_eq_iff.mpr (greensD_sup_right (proj_eq_iff.mp h1) (y ⊓ z))
        change GreensD (((x ⊔ y) ⊓ (x ⊔ z)) ⊓ (x ⊔ (y ⊓ z))) ((x ⊔ y) ⊓ (x ⊔ z))
        rw [← proj_eq_iff]
        have hd' := greensD_inf (greensD_refl ((x ⊔ y) ⊓ (x ⊔ z)))
          (greensD_symm (proj_eq_iff.mp hd))
        exact (proj_eq_iff.mpr hd').trans (congrArg proj (inf_self _))

@[simp, grind =] theorem proj_inf (x y : L) : proj (x ⊓ y) = proj x ⊓ proj y := rfl

@[simp, grind =] theorem proj_sup (x y : L) : proj (x ⊔ y) = proj x ⊔ proj y := rfl

theorem proj_le_iff {x y : L} : proj x ≤ proj y ↔ GreensD (x ⊓ y) x := Iff.rfl

theorem proj_mono {x y : L} (h : NatLE x y) : proj x ≤ proj y := by
  rw [proj_le_iff, h.1]
  exact greensD_refl x

/-- Leech's principal-cone theorem: for every element `a` in a strongly distributive skew lattice,
`PrincipalCone a` is a distributive lattice under the induced operations `⊓`, `⊔` and top `a`. -/
instance PrincipalCone.instDistribLattice (a : L) : DistribLattice (PrincipalCone a) where
  le u v := NatLE u.1 v.1
  le_refl u := NatLE.refl u.1
  le_trans _ _ _ := NatLE.trans
  le_antisymm _ _ hu hv := Subtype.ext (NatLE.antisymm hu hv)
  inf u v := ⟨u.1 ⊓ v.1, by
    refine ⟨?_, ?_⟩
    · rw [skew_inf_assoc, v.2.1]
    · rw [← skew_inf_assoc, u.2.2]⟩
  inf_le_left u v := by
    have hc : u.1 ⊓ v.1 = v.1 ⊓ u.1 := inf_comm_of_natLE u.2 v.2
    refine ⟨?_, ?_⟩
    · calc (u.1 ⊓ v.1) ⊓ u.1 = (v.1 ⊓ u.1) ⊓ u.1 := by rw [hc]
        _ = v.1 ⊓ u.1 := inf_inf_self_right v.1 u.1
        _ = u.1 ⊓ v.1 := hc.symm
    · exact inf_inf_self_left u.1 v.1
  inf_le_right u v := by
    refine ⟨?_, ?_⟩
    · exact inf_inf_self_right u.1 v.1
    · calc v.1 ⊓ (u.1 ⊓ v.1) = v.1 ⊓ (v.1 ⊓ u.1) := by rw [inf_comm_of_natLE u.2 v.2]
        _ = v.1 ⊓ u.1 := inf_inf_self_left v.1 u.1
        _ = u.1 ⊓ v.1 := inf_comm_of_natLE v.2 u.2
  le_inf u v w huv huw := by
    refine ⟨?_, ?_⟩
    · rw [← skew_inf_assoc, huv.1, huw.1]
    · rw [skew_inf_assoc, huw.2, huv.2]
  sup u v := ⟨u.1 ⊔ v.1, by
    refine ⟨?_, ?_⟩
    · rw [skew_sup_inf_right, u.2.1, v.2.1]
    · rw [skew_inf_sup_left, u.2.2, v.2.2]⟩
  le_sup_left u v := by
    refine ⟨skew_inf_sup_self_left u.1 v.1, ?_⟩
    calc (u.1 ⊔ v.1) ⊓ u.1 = (u.1 ⊓ u.1) ⊔ (v.1 ⊓ u.1) := skew_sup_inf_right u.1 v.1 u.1
      _ = u.1 ⊔ (u.1 ⊓ v.1) := by rw [inf_self, inf_comm_of_natLE v.2 u.2]
      _ = u.1 := skew_sup_inf_self_left u.1 v.1
  le_sup_right u v := by
    refine ⟨?_, skew_sup_inf_self_right u.1 v.1⟩
    calc v.1 ⊓ (u.1 ⊔ v.1) = (v.1 ⊓ u.1) ⊔ (v.1 ⊓ v.1) := skew_inf_sup_left v.1 u.1 v.1
      _ = (u.1 ⊓ v.1) ⊔ v.1 := by rw [inf_self, inf_comm_of_natLE v.2 u.2]
      _ = v.1 := skew_inf_sup_self_right u.1 v.1
  sup_le u v w huw hvw := by
    refine ⟨?_, ?_⟩
    · rw [skew_sup_inf_right, huw.1, hvw.1]
    · rw [skew_inf_sup_left, huw.2, hvw.2]
  le_sup_inf u v w := by
    have heq : (u.1 ⊔ v.1) ⊓ (u.1 ⊔ w.1) = u.1 ⊔ (v.1 ⊓ w.1) := by
      rw [skew_sup_inf_right, skew_inf_sup_left, skew_inf_sup_left, inf_self,
        skew_sup_inf_self_left, inf_comm_of_natLE v.2 u.2, ← skew_sup_assoc, skew_sup_inf_self_left]
    change NatLE ((u.1 ⊔ v.1) ⊓ (u.1 ⊔ w.1)) (u.1 ⊔ (v.1 ⊓ w.1))
    rw [heq]
    exact NatLE.refl _

@[simp, grind =] theorem PrincipalCone.coe_inf {a : L} (u v : PrincipalCone a) :
    (u ⊓ v).1 = u.1 ⊓ v.1 := rfl

@[simp, grind =] theorem PrincipalCone.coe_sup {a : L} (u v : PrincipalCone a) :
    (u ⊔ v).1 = u.1 ⊔ v.1 := rfl

/-- If a strongly distributive skew lattice `L` admits a global maximum element `1`, then `L` is
necessarily commutative (a distributive lattice). -/
theorem comm_of_isTop {topElem : L} (htop : ∀ x : L, NatLE x topElem) (x y : L) :
    x ⊓ y = y ⊓ x ∧ x ⊔ y = y ⊔ x :=
  ⟨inf_comm_of_natLE (htop x) (htop y), sup_comm_of_natLE (htop x) (htop y)⟩

end StrongDistrib

/-! ### 3. Top $\mathcal{D}$-class and commuting subsets -/

/-- An element `t` of a skew lattice belongs to the top $\mathcal{D}$-class iff `y ⊓ t ⊓ y = y`
for every `y` (equivalently, `[t]_{\mathcal{D}}` is the top element of $L / \mathcal{D}$). -/
@[expose] def IsTopElem {L : Type*} [Min L] (t : L) : Prop := ∀ y : L, y ⊓ t ⊓ y = y

@[grind =] theorem isTopElem_iff {L : Type*} [Min L] {t : L} :
    IsTopElem t ↔ ∀ y : L, y ⊓ t ⊓ y = y := Iff.rfl

/-- All top elements are $\mathcal{D}$-equivalent to one another. -/
theorem IsTopElem.greensD {L : Type*} [Min L] {t₁ t₂ : L}
    (ht₁ : IsTopElem t₁) (ht₂ : IsTopElem t₂) : GreensD t₁ t₂ :=
  ⟨ht₂ t₁, ht₁ t₂⟩

/-- In a strongly distributive skew lattice, `IsTopElem` is invariant under Green's
$\mathcal{D}$-relation. -/
theorem isTopElem_of_greensD {L : Type*} [StronglyDistributiveSkewLattice L] {t t' : L}
    (ht : IsTopElem t) (hd : GreensD t t') : IsTopElem t' := fun y ↦ by
  have hy : proj y ≤ proj t := by
    rw [proj_le_iff]
    refine ⟨?_, ?_⟩
    · calc (y ⊓ t) ⊓ y ⊓ (y ⊓ t) = (y ⊓ t ⊓ y) ⊓ (y ⊓ t) := rfl
        _ = y ⊓ (y ⊓ t) := by rw [ht y]
        _ = y ⊓ t := inf_inf_self_left y t
    · calc y ⊓ (y ⊓ t) ⊓ y = (y ⊓ t) ⊓ y := by rw [inf_inf_self_left]
        _ = y := ht y
  rw [proj_eq_iff.mpr hd] at hy
  have h2 := (proj_le_iff.mp hy).2
  rwa [inf_inf_self_left] at h2

/-- Characterization of `IsTopElem t` via `GreensD t t₀` for a fixed top element `t₀`. -/
theorem isTopElem_iff_greensD {L : Type*} [StronglyDistributiveSkewLattice L] {t₀ : L}
    (ht₀ : IsTopElem t₀) (t : L) : IsTopElem t ↔ GreensD t t₀ :=
  ⟨fun ht ↦ ht.greensD ht₀, fun hd ↦ isTopElem_of_greensD ht₀ (greensD_symm hd)⟩

/-- Sandwich projection `t' ⊓ x ⊓ t'` into `PrincipalCone t'` for any `t'`. -/
@[expose] def sandwichCone {L : Type*} [SkewLattice L] (t' x : L) : PrincipalCone t' :=
  ⟨t' ⊓ x ⊓ t', ⟨by rw [skew_inf_assoc, inf_self], by
    calc t' ⊓ (t' ⊓ x ⊓ t') = (t' ⊓ (t' ⊓ x)) ⊓ t' := (skew_inf_assoc t' (t' ⊓ x) t').symm
      _ = t' ⊓ x ⊓ t' := by rw [inf_inf_self_left]⟩⟩

@[simp, grind =] theorem sandwichCone_coe {L : Type*} [SkewLattice L] (t' x : L) :
    (sandwichCone t' x).1 = t' ⊓ x ⊓ t' := rfl

/-- When `t'` is a top element, `sandwichCone t' x` is $\mathcal{D}$-equivalent to `x`. -/
theorem greensD_sandwichCone {L : Type*} [StronglyDistributiveSkewLattice L] {t' : L}
    (ht' : IsTopElem t') (x : L) : GreensD (t' ⊓ x ⊓ t') x := by
  refine ⟨?_, ?_⟩
  · calc ((t' ⊓ x) ⊓ t') ⊓ x ⊓ (t' ⊓ x ⊓ t')
        = ((t' ⊓ x) ⊓ (t' ⊓ x)) ⊓ (t' ⊓ x ⊓ t') := by rw [skew_inf_assoc (t' ⊓ x) t' x]
      _ = (t' ⊓ x) ⊓ ((t' ⊓ x) ⊓ t') := by rw [inf_self]
      _ = ((t' ⊓ x) ⊓ (t' ⊓ x)) ⊓ t' := (skew_inf_assoc (t' ⊓ x) (t' ⊓ x) t').symm
      _ = t' ⊓ x ⊓ t' := by rw [inf_self]
  · calc x ⊓ (t' ⊓ x ⊓ t') ⊓ x
        = (x ⊓ t' ⊓ x) ⊓ (t' ⊓ x) := by simp only [skew_inf_assoc]
      _ = x ⊓ (t' ⊓ x) := by rw [ht' x]
      _ = x ⊓ t' ⊓ x := by rw [← skew_inf_assoc]
      _ = x := ht' x

/-- Order isomorphism between `PrincipalCone t` and `PrincipalCone t'` for any two top elements
`t, t'`, given by `x ↦ t' ⊓ x ⊓ t'`. -/
@[expose] def principalConeOrderIsoOfTop {L : Type*} [StronglyDistributiveSkewLattice L] {t t' : L}
    (ht : IsTopElem t) (ht' : IsTopElem t') : PrincipalCone t ≃o PrincipalCone t' where
  toFun u := sandwichCone t' u.1
  invFun v := sandwichCone t v.1
  left_inv u := Subtype.ext <| by
    have hd : GreensD (t ⊓ (t' ⊓ u.1 ⊓ t') ⊓ t) u.1 :=
      greensD_trans (greensD_sandwichCone ht _) (greensD_sandwichCone ht' u.1)
    exact eq_of_greensD_of_comm hd (inf_comm_of_natLE (sandwichCone t _).2 u.2)
  right_inv v := Subtype.ext <| by
    have hd : GreensD (t' ⊓ (t ⊓ v.1 ⊓ t) ⊓ t') v.1 :=
      greensD_trans (greensD_sandwichCone ht' _) (greensD_sandwichCone ht v.1)
    exact eq_of_greensD_of_comm hd (inf_comm_of_natLE (sandwichCone t' _).2 v.2)
  map_rel_iff' {u v} := by
    constructor
    · intro h
      have hp : proj (t' ⊓ u.1 ⊓ t') ≤ proj (t' ⊓ v.1 ⊓ t') := proj_mono h
      rw [proj_eq_iff.mpr (greensD_sandwichCone ht' u.1),
        proj_eq_iff.mpr (greensD_sandwichCone ht' v.1)] at hp
      have hd : GreensD (u.1 ⊓ v.1) u.1 := proj_le_iff.mp hp
      have hu1 : NatLE (u.1 ⊓ v.1) t :=
        ⟨by rw [skew_inf_assoc, v.2.1], by rw [← skew_inf_assoc, u.2.2]⟩
      have heq : u.1 ⊓ v.1 = u.1 :=
        eq_of_greensD_of_comm hd (inf_comm_of_natLE hu1 u.2)
      exact ⟨heq, (inf_comm_of_natLE v.2 u.2).trans heq⟩
    · intro h
      refine ⟨?_, ?_⟩
      · calc (t' ⊓ u.1 ⊓ t') ⊓ (t' ⊓ v.1 ⊓ t')
            = t' ⊓ ((u.1 ⊓ (t' ⊓ t')) ⊓ v.1) ⊓ t' := by simp only [skew_inf_assoc]
          _ = t' ⊓ (u.1 ⊓ t' ⊓ v.1) ⊓ t' := by rw [inf_self]
          _ = t' ⊓ (u.1 ⊓ t' ⊓ v.1 ⊓ t') := by simp only [skew_inf_assoc]
          _ = t' ⊓ (u.1 ⊓ v.1 ⊓ t' ⊓ t') := by rw [normal_band_inf u.1 t' v.1 t']
          _ = t' ⊓ u.1 ⊓ t' := by
            rw [skew_inf_assoc (u.1 ⊓ v.1), inf_self, h.1, ← skew_inf_assoc]
      · calc (t' ⊓ v.1 ⊓ t') ⊓ (t' ⊓ u.1 ⊓ t')
            = t' ⊓ ((v.1 ⊓ (t' ⊓ t')) ⊓ u.1) ⊓ t' := by simp only [skew_inf_assoc]
          _ = t' ⊓ (v.1 ⊓ t' ⊓ u.1) ⊓ t' := by rw [inf_self]
          _ = t' ⊓ (v.1 ⊓ t' ⊓ u.1 ⊓ t') := by simp only [skew_inf_assoc]
          _ = t' ⊓ (v.1 ⊓ u.1 ⊓ t' ⊓ t') := by rw [normal_band_inf v.1 t' u.1 t']
          _ = t' ⊓ u.1 ⊓ t' := by
            rw [skew_inf_assoc (v.1 ⊓ u.1), inf_self, h.2, ← skew_inf_assoc]

/-- A subset `s` of a skew lattice is commuting if all pairs in `s` commute under `⊓`. -/
@[expose] def Commuting {L : Type*} [Min L] (s : Set L) : Prop :=
  ∀ ⦃x y : L⦄, x ∈ s → y ∈ s → x ⊓ y = y ⊓ x

end SkewLattice

end PaperLib
