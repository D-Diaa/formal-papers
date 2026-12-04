/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.BelnapBilattice
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.PrimeIdeal

import PaperLib.Order.Filter.PrimeFilterSeparation

/-!
# Tetravalent Modal Algebras and the Generating Four-Element Algebra $\mathfrak{M}_{4m}$

This module formalizes Monteiro's variety of **tetravalent modal algebras** (**TMA**), their
equational arithmetic, structure-preserving homomorphisms (`TetravalentModalHom`), the four-element
generating algebra $\mathfrak{M}_{4m}$ supported on `BelnapFour`, the canonical Boolean-algebra
embedding, and Monteiro–Loureiro's prime-filter representation theorem showing that
$\mathfrak{M}_{4m}$ generates the variety of all tetravalent modal algebras.

## Main definitions

- `TetravalentModalAlgebra`: typeclass extending `InvolutionLattice.DeMorganAlgebra` by an
  epistemic modal operator `box : A → A` satisfying $\square a \wedge \neg a = 0$ and
  $\neg\square a \wedge a = \neg a \wedge a$.
- `TetravalentModalHom`: bundled homomorphisms of tetravalent modal algebras preserving `⊥`, `⊤`,
  `⊓`, `⊔`, `InvolutionLattice.inv`, and `TetravalentModalAlgebra.box`, with `id` and `comp`.
- `BelnapFour.box`, `BelnapFour.instTetravalentModalAlgebra`: the four-element tetravalent modal
  algebra $\mathfrak{M}_{4m}$ on `BelnapFour`.
- `BooleanAlgebra.toTetravalentModalAlgebra`: canonical tetravalent modal algebra on any
  `BooleanAlgebra` with $\square = \mathrm{id}$.
- `TetravalentModalAlgebra.primePairFun`, `TetravalentModalAlgebra.primeFilterHom`: evaluation
  homomorphism into `BelnapFour` ($\mathfrak{M}_{4m}$) induced by a prime ideal–filter partition.

## Main results

- `TetravalentModalAlgebra.inv_box_sup_self`, `TetravalentModalAlgebra.box_sup_inv`,
  `TetravalentModalAlgebra.box_sup_inv_box`, `TetravalentModalAlgebra.box_inf_inv_box`,
  `TetravalentModalAlgebra.box_le`, `TetravalentModalAlgebra.box_top`,
  `TetravalentModalAlgebra.box_bot`, `TetravalentModalAlgebra.box_mono`,
  `TetravalentModalAlgebra.box_box`, `TetravalentModalAlgebra.box_inf`,
  `TetravalentModalAlgebra.box_sup_box`, `TetravalentModalAlgebra.box_inv_box`,
  `TetravalentModalAlgebra.self_inf_box_inv`, `TetravalentModalAlgebra.box_box_inf_box`,
  `TetravalentModalAlgebra.box_box_sup_box`: fundamental algebraic identities of tetravalent
  modal algebras.
- `TetravalentModalAlgebra.le_sup_box_of_le_sup_of_inf_inv_le`: the disjunction-box splitting
  inequality $x \le y \vee z \land x \wedge \neg z \le y \implies x \le y \vee \square z$.
- `TetravalentModalAlgebra.exists_hom_belnapFour_separating`,
  `TetravalentModalAlgebra.le_iff_forall_hom_belnapFour`,
  `TetravalentModalAlgebra.eq_iff_forall_hom_belnapFour`: prime-filter representation into
  `BelnapFour` ($\mathfrak{M}_{4m}$) proving that $\mathfrak{M}_{4m}$ generates the variety of
  tetravalent modal algebras.

## References

- Josep Maria Font and Miquel Rius, *An abstract algebraic logic approach to tetravalent modal
  logics*, Journal of Symbolic Logic **65** (2000), `doi:10.2307/2586552`.
- Isabel Loureiro, *Prime spectrum of a tetravalent modal algebra*, Notre Dame Journal of Formal
  Logic **24** (1983), `doi:10.1305/ndjfl/1093870382`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002. `doi:10.1017/cbo9780511809088`, `ISBN 0-521-78451-4`, `MR1902334`.
- Stanley N. Burris and Hanamantagouda P. Sankappanavar, *A Course in Universal Algebra*, Graduate
  Texts in Mathematics, Vol. 78, Springer-Verlag, New York, 1981.
  `doi:10.1007/978-1-4613-8130-3`.

## Tags

tetravalent modal algebra, De Morgan algebra, Belnap-Dunn bilattice, prime filter,
variety generation
-/

public section

open InvolutionLattice

/-- A **tetravalent modal algebra** (TMA) expands a De Morgan algebra
(`InvolutionLattice.DeMorganAlgebra`) by a unary epistemic modal operator `box` ($\square$)
satisfying $\square a \wedge \neg a = 0$ and $\neg\square a \wedge a = \neg a \wedge a$ for all
$a$. -/
class TetravalentModalAlgebra (A : Type*) extends InvolutionLattice.DeMorganAlgebra A where
  /-- Epistemic necessity operator $\square : A \to A$. -/
  box : A → A
  /-- First TMA modal axiom: $\square a \wedge \neg a = 0$. -/
  box_inf_inv : ∀ a : A, box a ⊓ inv a = ⊥
  /-- Second TMA modal axiom: $\neg\square a \wedge a = \neg a \wedge a$. -/
  inv_box_inf_self : ∀ a : A, inv (box a) ⊓ a = inv a ⊓ a

attribute [simp, grind =] TetravalentModalAlgebra.box_inf_inv

namespace TetravalentModalAlgebra

variable {A : Type*} [TetravalentModalAlgebra A]

/-- Identity (i): $\neg\square a \vee a = 1$. -/
@[simp, grind =]
theorem inv_box_sup_self (a : A) : inv (box a) ⊔ a = ⊤ := by
  have h := congrArg inv (box_inf_inv a)
  simpa only [inv_inf, InvolutionLattice.inv_inv, inv_bot] using h

/-- Identity (ii): $\square a \vee \neg a = a \vee \neg a$. -/
theorem box_sup_inv (a : A) : box a ⊔ inv a = a ⊔ inv a := by
  have h := congrArg inv (inv_box_inf_self a)
  simpa only [inv_inf, InvolutionLattice.inv_inv] using h

/-- Identity (v): $\square a \le a$. -/
theorem box_le (a : A) : box a ≤ a := by
  have h : box a = box a ⊓ a := by
    calc
      box a = box a ⊓ (box a ⊔ inv a) := left_eq_inf.mpr le_sup_left
      _ = box a ⊓ (a ⊔ inv a) := by rw [box_sup_inv]
      _ = (box a ⊓ a) ⊔ (box a ⊓ inv a) := inf_sup_left (box a) a (inv a)
      _ = (box a ⊓ a) ⊔ ⊥ := by rw [box_inf_inv]
      _ = box a ⊓ a := sup_bot_eq _
  exact inf_eq_left.mp h.symm

private lemma inf_inv_box_eq_bot {z a : A} (hza : z ≤ a) (hzinv : z ⊓ inv a = ⊥) :
    z ⊓ inv (box a) = ⊥ := by
  apply le_bot_iff.mp
  calc
    z ⊓ inv (box a) ≤ z ⊓ (a ⊓ inv (box a)) :=
      le_inf inf_le_left (le_inf (le_trans inf_le_left hza) inf_le_right)
    _ = z ⊓ (inv (box a) ⊓ a) := by rw [inf_comm a (inv (box a))]
    _ = z ⊓ (inv a ⊓ a) := by rw [inv_box_inf_self]
    _ ≤ z ⊓ inv a := inf_le_inf_left z inf_le_left
    _ = ⊥ := hzinv

/-- Identity (iv): $\square a \wedge \neg\square a = 0$. -/
@[simp, grind =]
theorem box_inf_inv_box (a : A) : box a ⊓ inv (box a) = ⊥ :=
  inf_inv_box_eq_bot (box_le a) (box_inf_inv a)

/-- Reversed form of identity (iv): $\neg\square a \wedge \square a = 0$. -/
@[simp, grind =]
theorem inv_box_inf_box (a : A) : inv (box a) ⊓ box a = ⊥ := by
  rw [inf_comm, box_inf_inv_box]

/-- Identity (iii): $\square a \vee \neg\square a = 1$. -/
@[simp, grind =]
theorem box_sup_inv_box (a : A) : box a ⊔ inv (box a) = ⊤ := by
  have h := congrArg inv (box_inf_inv_box a)
  simpa only [inv_inf, InvolutionLattice.inv_inv, inv_bot, sup_comm] using h

/-- Reversed form of identity (iii): $\neg\square a \vee \square a = 1$. -/
@[simp, grind =]
theorem inv_box_sup_box (a : A) : inv (box a) ⊔ box a = ⊤ := by
  rw [sup_comm, box_sup_inv_box]

private lemma le_of_inf_inv_box_eq_bot {z b : A} (h0 : z ⊓ inv (box b) = ⊥) : z ≤ box b := by
  calc
    z = z ⊓ (box b ⊔ inv (box b)) := by rw [box_sup_inv_box, inf_top_eq]
    _ = (z ⊓ box b) ⊔ (z ⊓ inv (box b)) := inf_sup_left _ _ _
    _ = z ⊓ box b := by rw [h0, sup_bot_eq]
    _ ≤ box b := inf_le_right

/-- Identity (vii): $\square 0 = 0$. -/
@[simp, grind =]
theorem box_bot : box (⊥ : A) = ⊥ :=
  le_bot_iff.mp (box_le ⊥)

/-- Identity (vi): $\square 1 = 1$. -/
@[simp, grind =]
theorem box_top : box (⊤ : A) = ⊤ := by
  have h := box_sup_inv (⊤ : A)
  simpa only [inv_top, sup_bot_eq] using h

/-- Monotonicity of $\square$: $a \le b \implies \square a \le \square b$. -/
theorem box_mono {a b : A} (hab : a ≤ b) : box a ≤ box b := by
  apply le_of_inf_inv_box_eq_bot
  refine inf_inv_box_eq_bot (le_trans (box_le a) hab) (le_bot_iff.mp ?_)
  exact (inf_le_inf_left (box a) (inv_antitone hab)).trans_eq (box_inf_inv a)

/-- Identity (viii): $\square\square a = \square a$. -/
@[simp, grind =]
theorem box_box (a : A) : box (box a) = box a := by
  apply le_antisymm (box_le (box a))
  apply le_of_inf_inv_box_eq_bot
  rw [inf_comm, inv_box_inf_self, inv_box_inf_box]

/-- Identity (ix): $\square(a \wedge b) = \square a \wedge \square b$. -/
@[simp, grind =]
theorem box_inf (a b : A) : box (a ⊓ b) = box a ⊓ box b := by
  apply le_antisymm (le_inf (box_mono inf_le_left) (box_mono inf_le_right))
  apply le_of_inf_inv_box_eq_bot
  set z := box a ⊓ box b
  have hz_le : z ≤ a ⊓ b :=
    le_inf (le_trans inf_le_left (box_le a)) (le_trans inf_le_right (box_le b))
  refine inf_inv_box_eq_bot hz_le ?_
  rw [inv_inf, inf_sup_left]
  have ha : z ⊓ inv a = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right (inv a) inf_le_left).trans_eq (box_inf_inv a))
  have hb : z ⊓ inv b = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right (inv b) inf_le_right).trans_eq (box_inf_inv b))
  rw [ha, hb, sup_bot_eq]

/-- Identity (x): $\square(a \vee \square b) = \square a \vee \square b$. -/
@[simp, grind =]
theorem box_sup_box (a b : A) : box (a ⊔ box b) = box a ⊔ box b := by
  have hb_le : box b ≤ box (a ⊔ box b) :=
    (box_box b).symm.le.trans (box_mono (le_sup_right (a := a) (b := box b)))
  apply le_antisymm _ (sup_le (box_mono le_sup_left) hb_le)
  set z := box (a ⊔ box b)
  have hz_bot : z ⊓ (inv a ⊓ inv (box b)) = ⊥ := by
    have h := box_inf_inv (a ⊔ box b)
    rwa [inv_sup] at h
  have hz_le_boxb : z ⊓ inv (box a) ≤ box b := by
    apply le_of_inf_inv_box_eq_bot
    apply le_bot_iff.mp
    have hz_eq : z ⊓ inv (box a) ⊓ inv (box b) = z ⊓ ((z ⊓ inv (box a)) ⊓ inv (box b)) := by
      rw [← inf_assoc, ← inf_assoc, inf_idem]
    calc
      z ⊓ inv (box a) ⊓ inv (box b) = z ⊓ ((z ⊓ inv (box a)) ⊓ inv (box b)) := hz_eq
      _ ≤ z ⊓ (((a ⊔ box b) ⊓ inv (box a)) ⊓ inv (box b)) :=
        inf_le_inf_left z (inf_le_inf_right _ (inf_le_inf_right _ (box_le (a ⊔ box b))))
      _ = z ⊓ ((a ⊓ inv (box a) ⊓ inv (box b)) ⊔ (box b ⊓ inv (box a) ⊓ inv (box b))) := by
        rw [inf_sup_right, inf_sup_right]
      _ = z ⊓ ((inv (box a) ⊓ a ⊓ inv (box b)) ⊔ (box b ⊓ inv (box b) ⊓ inv (box a))) := by
        rw [inf_comm a (inv (box a)), inf_right_comm (box b) (inv (box a)) (inv (box b))]
      _ = z ⊓ ((inv a ⊓ a ⊓ inv (box b)) ⊔ (⊥ ⊓ inv (box a))) := by
        rw [inv_box_inf_self, box_inf_inv_box]
      _ = z ⊓ (inv a ⊓ a ⊓ inv (box b)) := by rw [bot_inf_eq, sup_bot_eq]
      _ ≤ z ⊓ (inv a ⊓ inv (box b)) := inf_le_inf_left z (inf_le_inf_right _ inf_le_left)
      _ = ⊥ := hz_bot
  calc
    z = z ⊓ (box a ⊔ inv (box a)) := by rw [box_sup_inv_box, inf_top_eq]
    _ = (z ⊓ box a) ⊔ (z ⊓ inv (box a)) := inf_sup_left _ _ _
    _ ≤ box a ⊔ box b := sup_le_sup inf_le_right hz_le_boxb

/-- Identity (xi): $\square\neg\square a = \neg\square a$. -/
@[simp, grind =]
theorem box_inv_box (a : A) : box (inv (box a)) = inv (box a) := by
  apply le_antisymm (box_le _)
  apply le_of_inf_inv_box_eq_bot
  rw [inf_comm, inv_box_inf_self, InvolutionLattice.inv_inv, box_inf_inv_box]

/-- Identity (xii): $a \wedge \square\neg a = 0$. -/
@[simp, grind =]
theorem self_inf_box_inv (a : A) : a ⊓ box (inv a) = ⊥ := by
  have h := box_inf_inv (inv a)
  rw [InvolutionLattice.inv_inv, inf_comm] at h
  exact h

/-- Reversed form of identity (xii): $\square\neg a \wedge a = 0$. -/
@[simp, grind =]
theorem box_inv_inf_self (a : A) : box (inv a) ⊓ a = ⊥ := by
  rw [inf_comm, self_inf_box_inv]

/-- Identity (xiii): $\square(\square a \wedge \square b) = \square a \wedge \square b$. -/
theorem box_box_inf_box (a b : A) : box (box a ⊓ box b) = box a ⊓ box b := by
  rw [box_inf, box_box, box_box]

/-- Identity (xiv): $\square(\square a \vee \square b) = \square a \vee \square b$. -/
theorem box_box_sup_box (a b : A) : box (box a ⊔ box b) = box a ⊔ box b := by
  rw [box_sup_box, box_box]

/-- Disjunction-box splitting inequality: in any tetravalent modal algebra, if $x \le y \vee z$ and
$x \wedge \neg z \le y$, then $x \le y \vee \square z$. -/
theorem le_sup_box_of_le_sup_of_inf_inv_le {x y z : A} (h1 : x ≤ y ⊔ z) (h2 : x ⊓ inv z ≤ y) :
    x ≤ y ⊔ box z := by
  have hxz : x ⊓ z ≤ box z ⊔ y := by
    calc
      x ⊓ z ≤ x ⊓ (z ⊔ inv z) := inf_le_inf_left x le_sup_left
      _ = x ⊓ (box z ⊔ inv z) := by rw [box_sup_inv]
      _ = (x ⊓ box z) ⊔ (x ⊓ inv z) := inf_sup_left _ _ _
      _ ≤ box z ⊔ y := sup_le_sup inf_le_right h2
  calc
    x = x ⊓ (y ⊔ z) := left_eq_inf.mpr h1
    _ = (x ⊓ y) ⊔ (x ⊓ z) := inf_sup_left _ _ _
    _ ≤ y ⊔ (box z ⊔ y) := sup_le_sup inf_le_right hxz
    _ = y ⊔ box z := by rw [sup_comm (box z) y, ← sup_assoc, sup_idem]

end TetravalentModalAlgebra

section Homomorphisms

/-- A homomorphism of **tetravalent modal algebras** (`TetravalentModalAlgebra`), preserving `⊥`,
`⊤`, `⊓`, `⊔`, `InvolutionLattice.inv`, and `TetravalentModalAlgebra.box`. -/
structure TetravalentModalHom (A B : Type*) [TetravalentModalAlgebra A]
    [TetravalentModalAlgebra B] extends BoundedLatticeHom A B where
  /-- Preservation of the De Morgan involution: $f(\neg a) = \neg f(a)$. -/
  map_inv' : ∀ a : A, toFun (inv a) = inv (toFun a)
  /-- Preservation of the modal operator: $f(\square a) = \square f(a)$. -/
  map_box' : ∀ a : A, toFun (TetravalentModalAlgebra.box a) =
    TetravalentModalAlgebra.box (toFun a)

namespace TetravalentModalHom

variable {A B C : Type*} [TetravalentModalAlgebra A] [TetravalentModalAlgebra B]
  [TetravalentModalAlgebra C]

/-- `FunLike` instance for `TetravalentModalHom`. -/
instance instFunLike : FunLike (TetravalentModalHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨f₀, _, _⟩
    rcases g with ⟨g₀, _, _⟩
    have hf₀ : f₀ = g₀ := DFunLike.coe_injective h
    subst hf₀
    rfl

/-- `BoundedLatticeHomClass` instance for `TetravalentModalHom`. -/
@[expose] instance instBoundedLatticeHomClass :
    BoundedLatticeHomClass (TetravalentModalHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

/-- Extensionality for `TetravalentModalHom`. -/
@[ext]
theorem ext {f g : TetravalentModalHom A B} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- `TetravalentModalHom` preserves `InvolutionLattice.inv`. -/
@[simp, grind =]
theorem map_inv (f : TetravalentModalHom A B) (a : A) : f (inv a) = inv (f a) :=
  f.map_inv' a

/-- `TetravalentModalHom` preserves `TetravalentModalAlgebra.box`. -/
@[simp, grind =]
theorem map_box (f : TetravalentModalHom A B) (a : A) :
    f (TetravalentModalAlgebra.box a) = TetravalentModalAlgebra.box (f a) :=
  f.map_box' a

/-- Identity homomorphism on a tetravalent modal algebra. -/
@[expose] def id : TetravalentModalHom A A where
  toBoundedLatticeHom := BoundedLatticeHom.id A
  map_inv' _ := rfl
  map_box' _ := rfl

/-- Evaluation of `TetravalentModalHom.id`. -/
@[simp, grind =]
theorem id_apply (a : A) : (id : TetravalentModalHom A A) a = a := rfl

/-- Composition of tetravalent modal algebra homomorphisms. -/
@[expose] def comp (g : TetravalentModalHom B C) (f : TetravalentModalHom A B) :
    TetravalentModalHom A C where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_inv' a := by
    change g (f (inv a)) = inv (g (f a))
    rw [f.map_inv, g.map_inv]
  map_box' a := by
    change g (f (TetravalentModalAlgebra.box a)) =
      TetravalentModalAlgebra.box (g (f a))
    rw [f.map_box, g.map_box]

/-- Evaluation of `TetravalentModalHom.comp`. -/
@[simp, grind =]
theorem comp_apply (g : TetravalentModalHom B C) (f : TetravalentModalHom A B) (a : A) :
    g.comp f a = g (f a) := rfl

end TetravalentModalHom

end Homomorphisms

section FourElementAndBooleanModels

namespace BelnapFour

/-- Epistemic necessity operator $\square$ on `BelnapFour`, mapping $\mathbf{t} \mapsto \mathbf{t}$
and $\mathbf{b}, \mathbf{n}, \mathbf{f} \mapsto \mathbf{f}$. -/
@[expose] def box : BelnapFour → BelnapFour
  | .t => .t
  | .b | .n | .f => .f

/-- Evaluation of `BelnapFour.box` at `BelnapFour.t`. -/
@[simp, grind =] lemma box_t : box .t = .t := rfl

/-- Evaluation of `BelnapFour.box` at `BelnapFour.b`. -/
@[simp, grind =] lemma box_b : box .b = .f := rfl

/-- Evaluation of `BelnapFour.box` at `BelnapFour.n`. -/
@[simp, grind =] lemma box_n : box .n = .f := rfl

/-- Evaluation of `BelnapFour.box` at `BelnapFour.f`. -/
@[simp, grind =] lemma box_f : box .f = .f := rfl

/-- `BelnapFour.box x` is designated if and only if $x = \mathbf{t}$. -/
theorem isDesignated_box_iff (x : BelnapFour) : (box x).IsDesignated ↔ x = .t := by
  cases x <;> decide

/-- Support-pair coordinates of `BelnapFour.box x`. -/
@[simp, grind =]
theorem toBoolPair_box (x : BelnapFour) :
    toBoolPair (box x) =
      ((toBoolPair x).1 && !(toBoolPair x).2,
        !((toBoolPair x).1 && !(toBoolPair x).2)) := by
  cases x <;> rfl

/-- Monteiro's four-element generating tetravalent modal algebra $\mathfrak{M}_{4m}$ on
`BelnapFour`. -/
instance instTetravalentModalAlgebra : TetravalentModalAlgebra BelnapFour where
  box := box
  box_inf_inv a := by cases a <;> rfl
  inv_box_inf_self a := by cases a <;> rfl

/-- Definitional agreement between `TetravalentModalAlgebra.box` and `BelnapFour.box`. -/
@[simp, grind =]
lemma tma_box_eq (x : BelnapFour) : TetravalentModalAlgebra.box x = box x := rfl

end BelnapFour

namespace BooleanAlgebra

/-- Canonical tetravalent modal algebra structure on any `BooleanAlgebra` with $\square =
\mathrm{id}$. -/
@[expose, instance_reducible]
def toTetravalentModalAlgebra (B : Type*) [BooleanAlgebra B] : TetravalentModalAlgebra B where
  box b := b
  box_inf_inv _ := inf_compl_eq_bot
  inv_box_inf_self _ := rfl

end BooleanAlgebra

end FourElementAndBooleanModels

section VarietyGeneration

namespace TetravalentModalAlgebra

open Order Ideal

/-- Evaluation map $h_{IF} : A \to \mathfrak{M}_{4m}$ associated to a prime ideal-filter
partition `IF : Order.Ideal.PrimePair A` of a tetravalent modal algebra `A`, sending $a \in A$ to
the support pair $(a \in IF.F, \neg a \in IF.F)$. -/
@[expose] noncomputable def primePairFun {A : Type*} [TetravalentModalAlgebra A]
    (IF : PrimePair A) (a : A) : BelnapFour := by
  classical
  exact BelnapFour.ofBool (decide (a ∈ IF.F)) (decide (inv a ∈ IF.F))

private lemma primePair_mem_F_iff_notMem_I {L : Type*} [Lattice L] (IF : PrimePair L) (x : L) :
    x ∈ IF.F ↔ x ∉ IF.I := by
  rw [← SetLike.mem_coe, ← IF.compl_I_eq_F, Set.mem_compl_iff, SetLike.mem_coe]

private lemma primePair_top_mem_F {L : Type*} [Lattice L] [BoundedOrder L] (IF : PrimePair L) :
    (⊤ : L) ∈ IF.F :=
  (primePair_mem_F_iff_notMem_I IF ⊤).mpr IF.I_isProper.top_notMem

private lemma primePair_bot_notMem_F {L : Type*} [Lattice L] [BoundedOrder L] (IF : PrimePair L) :
    (⊥ : L) ∉ IF.F :=
  fun h ↦ ((primePair_mem_F_iff_notMem_I IF ⊥).mp h) IF.I.bot_mem

private lemma primePair_sup_mem_F_iff {L : Type*} [Lattice L] (IF : PrimePair L) (a b : L) :
    a ⊔ b ∈ IF.F ↔ a ∈ IF.F ∨ b ∈ IF.F := by
  simp only [primePair_mem_F_iff_notMem_I, sup_mem_iff]
  tauto

private lemma primePair_box_mem_F_iff {A : Type*} [TetravalentModalAlgebra A] (IF : PrimePair A)
    (a : A) : box a ∈ IF.F ↔ a ∈ IF.F ∧ inv a ∉ IF.F := by
  constructor
  · intro hbox
    refine ⟨IF.F.mem_of_le (box_le a) hbox, fun hinv ↦ primePair_bot_notMem_F IF ?_⟩
    have h1 : box a ⊓ inv a ∈ IF.F := PFilter.inf_mem hbox hinv
    rwa [box_inf_inv] at h1
  · rintro ⟨ha, hninv⟩
    have hor : box a ⊔ inv (box a) ∈ IF.F := by
      rw [box_sup_inv_box]
      exact primePair_top_mem_F IF
    rw [primePair_sup_mem_F_iff] at hor
    rcases hor with h1 | h2
    · exact h1
    · exfalso
      have h3 : inv (box a) ⊓ a ∈ IF.F := PFilter.inf_mem h2 ha
      rw [inv_box_inf_self] at h3
      exact hninv (IF.F.mem_of_le inf_le_left h3)

private lemma primePair_inv_box_mem_F_iff {A : Type*} [TetravalentModalAlgebra A]
    (IF : PrimePair A) (a : A) : inv (box a) ∈ IF.F ↔ box a ∉ IF.F := by
  constructor
  · intro h1 h2
    have h3 : box a ⊓ inv (box a) ∈ IF.F := PFilter.inf_mem h2 h1
    rw [box_inf_inv_box] at h3
    exact primePair_bot_notMem_F IF h3
  · intro hnot
    have hor : box a ⊔ inv (box a) ∈ IF.F := by
      rw [box_sup_inv_box]
      exact primePair_top_mem_F IF
    rw [primePair_sup_mem_F_iff] at hor
    exact hor.resolve_left hnot

/-- `TetravalentModalAlgebra.primePairFun` defines a `TetravalentModalHom` from `A` into
`BelnapFour` ($\mathfrak{M}_{4m}$). -/
@[expose] noncomputable def primeFilterHom {A : Type*} [TetravalentModalAlgebra A]
    (IF : PrimePair A) : TetravalentModalHom A BelnapFour where
  toFun := primePairFun IF
  map_sup' a b := by
    classical
    have hF_sup : decide (a ⊔ b ∈ IF.F) = (decide (a ∈ IF.F) || decide (b ∈ IF.F)) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.or_eq_true, decide_eq_true_eq,
        decide_eq_true_eq]
      exact primePair_sup_mem_F_iff IF a b
    have hF_inf : decide (inv (a ⊔ b) ∈ IF.F) =
        (decide (inv a ∈ IF.F) && decide (inv b ∈ IF.F)) := by
      rw [inv_sup, Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq,
        decide_eq_true_eq]
      exact PFilter.inf_mem_iff
    change primePairFun IF (a ⊔ b) = BelnapFour.trSup (primePairFun IF a) (primePairFun IF b)
    simp only [primePairFun, BelnapFour.trSup_def, BelnapFour.toBoolPair_ofBool]
    exact congrArg₂ BelnapFour.ofBool hF_sup hF_inf
  map_inf' a b := by
    classical
    have hF_inf : decide (a ⊓ b ∈ IF.F) = (decide (a ∈ IF.F) && decide (b ∈ IF.F)) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq,
        decide_eq_true_eq]
      exact PFilter.inf_mem_iff
    have hF_sup : decide (inv (a ⊓ b) ∈ IF.F) =
        (decide (inv a ∈ IF.F) || decide (inv b ∈ IF.F)) := by
      rw [inv_inf, Bool.eq_iff_iff, decide_eq_true_eq, Bool.or_eq_true, decide_eq_true_eq,
        decide_eq_true_eq]
      exact primePair_sup_mem_F_iff IF (inv a) (inv b)
    change primePairFun IF (a ⊓ b) = BelnapFour.trInf (primePairFun IF a) (primePairFun IF b)
    simp only [primePairFun, BelnapFour.trInf_def, BelnapFour.toBoolPair_ofBool]
    exact congrArg₂ BelnapFour.ofBool hF_inf hF_sup
  map_top' := by
    classical
    change primePairFun IF ⊤ = BelnapFour.t
    simp [primePairFun, inv_top, primePair_top_mem_F IF, primePair_bot_notMem_F IF]
  map_bot' := by
    classical
    change primePairFun IF ⊥ = BelnapFour.f
    simp [primePairFun, inv_bot, primePair_top_mem_F IF, primePair_bot_notMem_F IF]
  map_inv' a := by
    classical
    change primePairFun IF (inv a) = BelnapFour.neg (primePairFun IF a)
    apply BelnapFour.equivBoolProd.injective
    simp [primePairFun, InvolutionLattice.inv_inv]
  map_box' a := by
    classical
    change primePairFun IF (box a) = BelnapFour.box (primePairFun IF a)
    have hbox_eq : BelnapFour.box (primePairFun IF a) =
        BelnapFour.ofBool (decide (a ∈ IF.F) && !decide (inv a ∈ IF.F))
          (!(decide (a ∈ IF.F) && !decide (inv a ∈ IF.F))) := by
      apply BelnapFour.equivBoolProd.injective
      simp [primePairFun]
    rw [hbox_eq]
    have hb1 : decide (box a ∈ IF.F) = (decide (a ∈ IF.F) && !decide (inv a ∈ IF.F)) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not]
      exact primePair_box_mem_F_iff IF a
    refine congrArg₂ BelnapFour.ofBool hb1 ?_
    rw [← hb1, Bool.eq_iff_iff, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    exact primePair_inv_box_mem_F_iff IF a

/-- Evaluation of `TetravalentModalAlgebra.primeFilterHom`. -/
@[simp, grind =]
theorem primeFilterHom_apply {A : Type*} [TetravalentModalAlgebra A] (IF : PrimePair A)
    (a : A) : primeFilterHom IF a = primePairFun IF a := rfl

/-- Prime ideal separation in any distributive lattice: if $a \not\le b$, there exists a prime
ideal-filter partition `IF : Order.Ideal.PrimePair L` with $a \in IF.F$ and $b \notin IF.F$. -/
private theorem exists_primePair_separating {L : Type*} [DistribLattice L] {a b : L}
    (hab : ¬a ≤ b) : ∃ IF : PrimePair L, a ∈ IF.F ∧ b ∉ IF.F := by
  obtain ⟨P, hP, haP, hbP⟩ := PaperLib.PFilter.exists_prime_separating hab
  exact ⟨hP.toPrimePair, haP, hbP⟩

/-- Separating homomorphism into $\mathfrak{M}_{4m}$ (`BelnapFour`): if $a \not\le b$ in a
tetravalent modal algebra `A`, there exists $h : A \to \mathfrak{M}_{4m}$ such that $h(a)$ is
designated while $h(b)$ is not designated. -/
theorem exists_hom_belnapFour_separating {A : Type*} [TetravalentModalAlgebra A] {a b : A}
    (hab : ¬a ≤ b) :
    ∃ h : TetravalentModalHom A BelnapFour, (h a).IsDesignated ∧ ¬(h b).IsDesignated := by
  classical
  obtain ⟨IF, haF, hbF⟩ := exists_primePair_separating hab
  refine ⟨primeFilterHom IF, ?_, ?_⟩
  · simp [primePairFun, haF]
  · simp [primePairFun, hbF]

/-- **Monteiro–Loureiro variety generation theorem**: in any tetravalent modal algebra `A`, an
inequality $a \le b$ holds if and only if $h(a) \le h(b)$ in $\mathfrak{M}_{4m}$ (`BelnapFour`)
for every homomorphism $h : A \to \mathfrak{M}_{4m}$. -/
theorem le_iff_forall_hom_belnapFour {A : Type*} [TetravalentModalAlgebra A] (a b : A) :
    a ≤ b ↔ ∀ h : TetravalentModalHom A BelnapFour, h a ≤ h b := by
  constructor
  · intro hab h
    exact OrderHomClass.mono h hab
  · intro hall
    by_contra hab
    obtain ⟨h, haD, hbND⟩ := exists_hom_belnapFour_separating hab
    have hle := hall h
    rw [BelnapFour.le_iff] at hle
    exact hbND (hle.1 haD)

/-- **Equational completeness of $\mathfrak{M}_{4m}$**: an equation $a = b$ holds in a tetravalent
modal algebra `A` if and only if $h(a) = h(b)$ for every homomorphism $h : A \to \mathfrak{M}_{4m}$.
-/
theorem eq_iff_forall_hom_belnapFour {A : Type*} [TetravalentModalAlgebra A] (a b : A) :
    a = b ↔ ∀ h : TetravalentModalHom A BelnapFour, h a = h b := by
  constructor
  · rintro rfl _
    rfl
  · intro hall
    apply le_antisymm
    · exact (le_iff_forall_hom_belnapFour a b).mpr fun h ↦ le_of_eq (hall h)
    · exact (le_iff_forall_hom_belnapFour b a).mpr fun h ↦ le_of_eq (hall h).symm

end TetravalentModalAlgebra

end VarietyGeneration
