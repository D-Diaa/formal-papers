/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Lattice.BrouwerZadehLattice
public import PaperLib.Order.Lattice.OrdinalSum
public import PaperLib.Order.Lattice.WithBotTop

/-!
# Brouwer–Zadeh Structures on Bounded Extensions and Self-Dual Glued Ordinal Sums

Building on `WithBotTop`, `OrdinalSum`, and `BZLattice`, this module equips the Brouwer–Zadeh
bounded extension $\mathrm{B}(K)$ (`PaperLib.Order.Lattice.BZBoundedExt K`) and the self-dual
glued ordinal sum $L \oplus L^d$ (`OrdinalSum L Lᵒᵈ`) with order-reversing involutions,
pseudo-Kleene, Kleene, and antiortholattice structures, and establishes canonical order
isomorphisms for their congruence lattices:

1. **Bounded extensions (`PaperLib.Order.Lattice.BZBoundedExt K`)**:
   - Dedicated 1-field wrapper around `WithBotTop K` carrying
     `PaperLib.Order.Lattice.BZBoundedExt.orderIsoWithBotTop`,
     `PaperLib.Order.Lattice.BZBoundedExt.orderEmbedding`, and the bounded involution
     `PaperLib.Order.Lattice.BZBoundedExt.inv`, inheriting Kleene regularity, De Morgan,
     pseudo-Kleene, Kleene, and antiortholattice structures, with
     $\mathrm{Con}_{\mathbb{IL}}(K) \simeq_o \mathrm{Con}_{\mathbb{IL}, 0}(\mathrm{B}(K))$
     (`PaperLib.Order.Lattice.BZBoundedExt.invConZeroOrderIso`),
     $\mathrm{Con}_{\mathbb{BZL}}(\mathrm{B}(K)) \simeq_o \mathrm{Con}_{\mathbb{IL}}(K)^\top$
     (`PaperLib.Order.Lattice.BZBoundedExt.bzConOrderIso`), and
     $\mathrm{Con}_{\mathbb{BZL}}(\mathrm{B}(K)) \simeq_o \mathrm{Con}_{\mathbb{IL}}(K) \oplus
     \mathcal{L}_2$ (`PaperLib.Order.Lattice.BZBoundedExt.bzConOrderIsoOrdinalSum`).
2. **Self-dual glued ordinal sums $L \oplus L^d$ (`OrdinalSum L Lᵒᵈ`)**:
   - Reflection involution `PaperLib.Order.Lattice.OrdinalSum.selfDualInv`, Kleene regularity
     `PaperLib.Order.Lattice.OrdinalSum.isKleeneRegular_selfDual`, $\mathrm{Con}(L) \simeq_o
     \mathrm{Con}_{\mathbb{IL}}(L \oplus L^d)$
     (`PaperLib.Order.Lattice.OrdinalSum.invConOrderIso`), pseudo-Kleene, Kleene, De Morgan, and
     antiortholattice structures for bounded lattices `L`, and
     $\mathrm{Con}_{\mathbb{BZL}}(L \oplus L^d) \simeq_o \mathrm{Con}_0(L)^\top$
     (`PaperLib.Order.Lattice.OrdinalSum.bzConOrderIso`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Order.Lattice.BZBoundedExt`, `PaperLib.Order.Lattice.BZBoundedExt.coe`,
  `PaperLib.Order.Lattice.BZBoundedExt.orderIsoWithBotTop`,
  `PaperLib.Order.Lattice.BZBoundedExt.orderEmbedding`, `PaperLib.Order.Lattice.BZBoundedExt.inv`:
  the bounded extension $\mathrm{B}(K)$, interior inclusion, and order-reversing involution.
* `PaperLib.Order.Lattice.BZBoundedExt.instBoundedInvolutionLattice`,
  `PaperLib.Order.Lattice.BZBoundedExt.instPseudoKleeneAlgebra`,
  `PaperLib.Order.Lattice.BZBoundedExt.instAntiortholattice`: algebraic instances on
  `BZBoundedExt K`.
* `PaperLib.Order.Lattice.BZBoundedExt.liftCon`, `PaperLib.Order.Lattice.BZBoundedExt.restrictCon`,
  `PaperLib.Order.Lattice.BZBoundedExt.liftInvCon`,
  `PaperLib.Order.Lattice.BZBoundedExt.restrictInvCon`,
  `PaperLib.Order.Lattice.BZBoundedExt.invConZeroOrderIso`,
  `PaperLib.Order.Lattice.BZBoundedExt.bzConOrderIso`,
  `PaperLib.Order.Lattice.BZBoundedExt.bzConOrderIsoOrdinalSum`: congruence lifts, restrictions,
  and order isomorphisms for $\mathrm{B}(K)$.
* `PaperLib.Order.Lattice.OrdinalSum.preSelfDualInv`,
  `PaperLib.Order.Lattice.OrdinalSum.selfDualInv`,
  `PaperLib.Order.Lattice.OrdinalSum.instInvolutionLatticeSelfDual`,
  `PaperLib.Order.Lattice.OrdinalSum.selfDualCon`,
  `PaperLib.Order.Lattice.OrdinalSum.invConOrderIso`: reflection involution and involution
  congruence lift on $L \oplus L^d$.
* `PaperLib.Order.Lattice.OrdinalSum.instBoundedInvolutionLatticeSelfDual`,
  `PaperLib.Order.Lattice.OrdinalSum.instPseudoKleeneAlgebraSelfDual`,
  `PaperLib.Order.Lattice.OrdinalSum.instAntiortholatticeSelfDual`,
  `PaperLib.Order.Lattice.OrdinalSum.invConZeroOrderIso`,
  `PaperLib.Order.Lattice.OrdinalSum.bzConOrderIso`: antiortholattice structure and
  Brouwer–Zadeh congruence decomposition on $L \oplus L^d$.

## Main results

* `PaperLib.Order.Lattice.BZBoundedExt.isKleeneRegular_of_isKleeneRegular`,
  `PaperLib.Order.Lattice.BZBoundedExt.eq_bot_or_eq_top_of_inf_inv_eq_bot`,
  `PaperLib.Order.Lattice.BZBoundedExt.isAntiortholattice`,
  `PaperLib.Order.Lattice.BZBoundedExt.brouwer_coe`: Kleene regularity and antiortholattice
  structure of $\mathrm{B}(K)$.
* `PaperLib.Order.Lattice.mk_invConZero_bzBoundedExt`,
  `PaperLib.Order.Lattice.mk_bzLatticeCon_bzBoundedExt`: congruence cardinality identities for
  $\mathrm{B}(K)$.
* `PaperLib.Order.Lattice.OrdinalSum.inf_inv_le_inl_top`,
  `PaperLib.Order.Lattice.OrdinalSum.inl_top_le_sup_inv`,
  `PaperLib.Order.Lattice.OrdinalSum.isKleeneRegular_selfDual`,
  `PaperLib.Order.Lattice.OrdinalSum.eq_bot_or_eq_top_of_inf_inv_eq_bot_selfDual`,
  `PaperLib.Order.Lattice.OrdinalSum.isAntiortholattice_selfDual`: Kleene regularity and
  antiortholattice structure of $L \oplus L^d$.
* `PaperLib.Order.Lattice.mk_invLatticeCon_ordinalSum_selfDual`,
  `PaperLib.Order.Lattice.mk_bzLatticeCon_ordinalSum_selfDual`,
  `PaperLib.Order.Lattice.mk_bzLatticeCon_ordinalSum_selfDual_of_isZeroRegular`: congruence
  cardinality identities and simplicity criterion for $L \oplus L^d$.

## References

* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Cambridge University Press, New York, xii+298, Ch. 1--2 & Ch. 11, doi:10.1017/cbo9780511809088,
  ISBN 0-521-78451-4, MR1902334.
* [G. Grätzer, *Lattice Theory: Foundation*][Gratzer2011] (2011), Springer, Basel, xxx+614, Ch. I &
  Ch. III, doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1, MR2768581.

## Tags

Brouwer-Zadeh lattice, antiortholattice, pseudo-Kleene algebra, Kleene regularity, glued ordinal
sum, congruence lattice
-/

public section

namespace PaperLib.Order.Lattice

section BZBoundedExtOrder

/-- The Brouwer–Zadeh bounded extension $\mathrm{B}(K)$ of a type `K`, wrapping `WithBotTop K`
as a 1-field structure so bounded involution, pseudo-Kleene, and antiortholattice typeclass
instances can be registered without polluting the reducible `abbrev WithBotTop`. -/
@[ext]
structure BZBoundedExt (K : Type*) where
  /-- Underlying element of `WithBotTop K`. -/
  toWithBotTop : WithBotTop K

namespace BZBoundedExt

/-- Bottom element of `BZBoundedExt K`. -/
instance instBot {K : Type*} : Bot (BZBoundedExt K) := ⟨⟨⊥⟩⟩

/-- Top element of `BZBoundedExt K`. -/
instance instTop {K : Type*} : Top (BZBoundedExt K) := ⟨⟨⊤⟩⟩

/-- Interior inclusion sending `x : K` to `⟨WithBotTop.coe x⟩` in `BZBoundedExt K`. -/
@[expose]
def coe {K : Type*} (x : K) : BZBoundedExt K := ⟨WithBotTop.coe x⟩

/-- Definitional unfolding of `BZBoundedExt.coe`. -/
lemma coe_def {K : Type*} (x : K) : coe x = ⟨WithBotTop.coe x⟩ := rfl

/-- Coercion from `K` into `BZBoundedExt K`. -/
instance instCoe {K : Type*} : Coe K (BZBoundedExt K) := ⟨coe⟩

/-- The underlying `WithBotTop` element of $\bot$ in `BZBoundedExt K` is $\bot$. -/
@[simp, grind =] lemma toWithBotTop_bot {K : Type*} : (⊥ : BZBoundedExt K).toWithBotTop = ⊥ := rfl

/-- The underlying `WithBotTop` element of $\top$ in `BZBoundedExt K` is $\top$. -/
@[simp, grind =] lemma toWithBotTop_top {K : Type*} : (⊤ : BZBoundedExt K).toWithBotTop = ⊤ := rfl

/-- The underlying `WithBotTop` element of `coe x` is `WithBotTop.coe x`. -/
@[simp, grind =]
lemma toWithBotTop_coe {K : Type*} (x : K) : (coe x).toWithBotTop = WithBotTop.coe x := rfl

/-- Wrapping $\bot : \mathrm{WithBotTop}\;K$ gives $\bot : \mathrm{BZBoundedExt}\;K$. -/
@[simp, grind =] lemma mk_bot {K : Type*} : (⟨⊥⟩ : BZBoundedExt K) = ⊥ := rfl

/-- Wrapping $\top : \mathrm{WithBotTop}\;K$ gives $\top : \mathrm{BZBoundedExt}\;K$. -/
@[simp, grind =] lemma mk_top {K : Type*} : (⟨⊤⟩ : BZBoundedExt K) = ⊤ := rfl

/-- `BZBoundedExt K` is always nontrivial because `⊥ ≠ ⊤`. -/
instance instNontrivial {K : Type*} : Nontrivial (BZBoundedExt K) :=
  ⟨⟨⊥, ⊤, fun h ↦ WithBotTop.bot_ne_top (congr_arg toWithBotTop h)⟩⟩

/-- The interior inclusion `BZBoundedExt.coe` is injective. -/
lemma coe_injective {K : Type*} : Function.Injective (@coe K) :=
  fun _ _ h ↦ WithBotTop.coe_injective (congr_arg toWithBotTop h)

/-- Injectivity equivalence for `BZBoundedExt.coe`. -/
@[simp, grind =]
lemma coe_inj {K : Type*} {x y : K} : (coe x : BZBoundedExt K) = coe y ↔ x = y :=
  coe_injective.eq_iff

/-- Every interior element `coe x` is distinct from $\bot$. -/
lemma coe_ne_bot {K : Type*} (x : K) : (coe x : BZBoundedExt K) ≠ ⊥ :=
  fun h ↦ WithBotTop.coe_ne_bot x (congr_arg toWithBotTop h)

/-- Every interior element `coe x` is distinct from $\top$. -/
lemma coe_ne_top {K : Type*} (x : K) : (coe x : BZBoundedExt K) ≠ ⊤ :=
  fun h ↦ WithBotTop.coe_ne_top x (congr_arg toWithBotTop h)

/-- The bottom and top elements of `BZBoundedExt K` are distinct. -/
lemma bot_ne_top {K : Type*} : (⊥ : BZBoundedExt K) ≠ ⊤ :=
  fun h ↦ WithBotTop.bot_ne_top (congr_arg toWithBotTop h)

/-- Case split on an element of `BZBoundedExt K`: $\bot$, $\top$, or an interior element `coe x`.
-/
lemma eq_bot_or_eq_top_or_exists_coe {K : Type*} (z : BZBoundedExt K) :
    z = ⊥ ∨ z = ⊤ ∨ ∃ x : K, z = coe x := by
  rcases WithBotTop.eq_bot_or_eq_top_or_exists_coe z.toWithBotTop with h | h | ⟨x, hx⟩
  exacts [Or.inl (BZBoundedExt.ext h), Or.inr (Or.inl (BZBoundedExt.ext h)),
    Or.inr (Or.inr ⟨x, BZBoundedExt.ext hx⟩)]

/-- Preorder on `BZBoundedExt K` induced from `WithBotTop K`. -/
instance instPreorder {K : Type*} [Preorder K] : Preorder (BZBoundedExt K) :=
  Preorder.lift toWithBotTop

/-- Order comparison in `BZBoundedExt K` reduces to `WithBotTop K`. -/
@[simp, grind =]
lemma toWithBotTop_le_toWithBotTop {K : Type*} [Preorder K] {z w : BZBoundedExt K} :
    z.toWithBotTop ≤ w.toWithBotTop ↔ z ≤ w := Iff.rfl

/-- `BZBoundedExt.coe` reflects and preserves order. -/
@[simp, grind =]
lemma coe_le_coe {K : Type*} [Preorder K] {x y : K} :
    (coe x : BZBoundedExt K) ≤ coe y ↔ x ≤ y := WithBotTop.coe_le_coe

/-- The top element $\top$ never lies below an interior element `coe x`. -/
lemma not_top_le_coe {K : Type*} [Preorder K] (x : K) : ¬ ((⊤ : BZBoundedExt K) ≤ coe x) :=
  WithBotTop.not_top_le_coe x

/-- An interior element `coe x` never lies below the bottom element $\bot$. -/
lemma not_coe_le_bot {K : Type*} [Preorder K] (x : K) : ¬ ((coe x : BZBoundedExt K) ≤ ⊥) :=
  WithBotTop.not_coe_le_bot x

/-- Partial order on `BZBoundedExt K` induced from `WithBotTop K`. -/
instance instPartialOrder {K : Type*} [PartialOrder K] : PartialOrder (BZBoundedExt K) :=
  PartialOrder.lift toWithBotTop fun _ _ ↦ BZBoundedExt.ext

/-- Bounded order on `BZBoundedExt K` with `⊥` and `⊤`. -/
instance instBoundedOrder {K : Type*} [PartialOrder K] : BoundedOrder (BZBoundedExt K) where
  bot := ⊥
  bot_le z := (bot_le : (⊥ : WithBotTop K) ≤ z.toWithBotTop)
  top := ⊤
  le_top z := (le_top : z.toWithBotTop ≤ (⊤ : WithBotTop K))

/-- Canonical order isomorphism `BZBoundedExt K ≃o WithBotTop K`. -/
@[expose]
def orderIsoWithBotTop (K : Type*) [PartialOrder K] : BZBoundedExt K ≃o WithBotTop K where
  toFun := toWithBotTop
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- The underlying function of `BZBoundedExt.orderIsoWithBotTop` is `toWithBotTop`. -/
lemma orderIsoWithBotTop_def (K : Type*) [PartialOrder K] :
    (orderIsoWithBotTop K : BZBoundedExt K → WithBotTop K) = toWithBotTop := rfl

/-- Evaluation of `BZBoundedExt.orderIsoWithBotTop` on an element of `BZBoundedExt K`. -/
@[simp, grind =]
lemma orderIsoWithBotTop_apply {K : Type*} [PartialOrder K] (z : BZBoundedExt K) :
    orderIsoWithBotTop K z = z.toWithBotTop := rfl

/-- Evaluation of the inverse of `BZBoundedExt.orderIsoWithBotTop`. -/
@[simp, grind =]
lemma orderIsoWithBotTop_symm_apply {K : Type*} [PartialOrder K] (w : WithBotTop K) :
    (orderIsoWithBotTop K).symm w = ⟨w⟩ := rfl

/-- Canonical interior order embedding `K ↪o BZBoundedExt K`. -/
@[expose]
def orderEmbedding {K : Type*} [PartialOrder K] : K ↪o BZBoundedExt K :=
  WithBotTop.orderEmbedding.trans (orderIsoWithBotTop K).symm.toOrderEmbedding

/-- Definitional unfolding of `BZBoundedExt.orderEmbedding`. -/
lemma orderEmbedding_def {K : Type*} [PartialOrder K] :
    (orderEmbedding : K ↪o BZBoundedExt K) =
      WithBotTop.orderEmbedding.trans (orderIsoWithBotTop K).symm.toOrderEmbedding := rfl

/-- Evaluation of `BZBoundedExt.orderEmbedding` on an element of `K`. -/
@[simp, grind =]
lemma orderEmbedding_apply {K : Type*} [PartialOrder K] (x : K) : orderEmbedding x = coe x := rfl

/-- Lattice structure on `BZBoundedExt K` induced from `WithBotTop K`. -/
instance instLattice {K : Type*} [Lattice K] : Lattice (BZBoundedExt K) where
  sup z w := ⟨z.toWithBotTop ⊔ w.toWithBotTop⟩
  le_sup_left z w := (le_sup_left : z.toWithBotTop ≤ z.toWithBotTop ⊔ w.toWithBotTop)
  le_sup_right z w := (le_sup_right : w.toWithBotTop ≤ z.toWithBotTop ⊔ w.toWithBotTop)
  sup_le z w u h₁ h₂ := (sup_le h₁ h₂ : z.toWithBotTop ⊔ w.toWithBotTop ≤ u.toWithBotTop)
  inf z w := ⟨z.toWithBotTop ⊓ w.toWithBotTop⟩
  inf_le_left z w := (inf_le_left : z.toWithBotTop ⊓ w.toWithBotTop ≤ z.toWithBotTop)
  inf_le_right z w := (inf_le_right : z.toWithBotTop ⊓ w.toWithBotTop ≤ w.toWithBotTop)
  le_inf z w u h₁ h₂ := (le_inf h₁ h₂ : z.toWithBotTop ≤ w.toWithBotTop ⊓ u.toWithBotTop)

/-- `toWithBotTop` preserves binary joins. -/
@[simp, grind =] lemma toWithBotTop_sup {K : Type*} [Lattice K] (z w : BZBoundedExt K) :
    (z ⊔ w).toWithBotTop = z.toWithBotTop ⊔ w.toWithBotTop := rfl

/-- `toWithBotTop` preserves binary meets. -/
@[simp, grind =] lemma toWithBotTop_inf {K : Type*} [Lattice K] (z w : BZBoundedExt K) :
    (z ⊓ w).toWithBotTop = z.toWithBotTop ⊓ w.toWithBotTop := rfl

/-- `BZBoundedExt.coe` preserves binary joins. -/
@[simp, grind =]
lemma coe_sup {K : Type*} [Lattice K] (x y : K) :
    (coe (x ⊔ y) : BZBoundedExt K) = coe x ⊔ coe y := BZBoundedExt.ext (WithBotTop.coe_sup x y)

/-- `BZBoundedExt.coe` preserves binary meets. -/
@[simp, grind =]
lemma coe_inf {K : Type*} [Lattice K] (x y : K) :
    (coe (x ⊓ y) : BZBoundedExt K) = coe x ⊓ coe y := BZBoundedExt.ext (WithBotTop.coe_inf x y)

/-- In `BZBoundedExt K`, a meet equals $\bot$ if and only if one of the operands equals $\bot$. -/
@[simp, grind =]
lemma inf_eq_bot_iff {K : Type*} [Lattice K] (z w : BZBoundedExt K) :
    z ⊓ w = ⊥ ↔ z = ⊥ ∨ w = ⊥ := by
  rw [BZBoundedExt.ext_iff, BZBoundedExt.ext_iff, BZBoundedExt.ext_iff]
  exact WithBotTop.inf_eq_bot_iff z.toWithBotTop w.toWithBotTop

/-- In `BZBoundedExt K`, a join equals $\top$ if and only if one of the operands equals $\top$. -/
@[simp, grind =]
lemma sup_eq_top_iff {K : Type*} [Lattice K] (z w : BZBoundedExt K) :
    z ⊔ w = ⊤ ↔ z = ⊤ ∨ w = ⊤ := by
  rw [BZBoundedExt.ext_iff, BZBoundedExt.ext_iff, BZBoundedExt.ext_iff]
  exact WithBotTop.sup_eq_top_iff z.toWithBotTop w.toWithBotTop

/-- Distributive lattice structure on `BZBoundedExt K` when `K` is a distributive lattice. -/
instance instDistribLattice {K : Type*} [DistribLattice K] : DistribLattice (BZBoundedExt K) where
  le_sup_inf z w u := DistribLattice.le_sup_inf z.toWithBotTop w.toWithBotTop u.toWithBotTop

end BZBoundedExt

end BZBoundedExtOrder

section BZBoundedExtInvolution

namespace BZBoundedExt

variable {K : Type*} [InvolutionLattice K]

/-- Order-reversing involution on `BZBoundedExt K` swapping `⊥` and `⊤` and applying
`InvolutionLattice.inv` on interior elements `BZBoundedExt.coe x`. -/
@[expose]
def inv (z : BZBoundedExt K) : BZBoundedExt K :=
  ⟨WithBotTop.rec ⊤ (fun x ↦ WithBotTop.coe (InvolutionLattice.inv x)) ⊥ z.toWithBotTop⟩

/-- Definitional unfolding of `BZBoundedExt.inv`. -/
lemma inv_def (z : BZBoundedExt K) :
    inv z =
      ⟨WithBotTop.rec ⊤ (fun x ↦ WithBotTop.coe (InvolutionLattice.inv x)) ⊥ z.toWithBotTop⟩ :=
  rfl

/-- `BZBoundedExt.inv` sends $\bot$ to $\top$. -/
@[simp, grind =] lemma inv_bot_eq : inv (⊥ : BZBoundedExt K) = ⊤ := rfl

/-- `BZBoundedExt.inv` sends $\top$ to $\bot$. -/
@[simp, grind =] lemma inv_top_eq : inv (⊤ : BZBoundedExt K) = ⊥ := rfl

/-- Evaluation of `BZBoundedExt.inv` on an interior element `coe x`. -/
@[simp, grind =]
lemma inv_coe_eq (x : K) : inv (coe x) = coe (InvolutionLattice.inv x) := rfl

/-- The operation `BZBoundedExt.inv` on `BZBoundedExt K` is involutive. -/
@[simp, grind =]
lemma inv_inv (z : BZBoundedExt K) : inv (inv z) = z := by
  apply BZBoundedExt.ext
  rcases z with ⟨w⟩
  induction w using WithBotTop.rec with
  | bot => rfl
  | coe x => exact congr_arg WithBotTop.coe (InvolutionLattice.inv_inv x)
  | top => rfl

/-- The operation `BZBoundedExt.inv` on `BZBoundedExt K` is order-reversing. -/
lemma inv_antitone ⦃z w : BZBoundedExt K⦄ (hzw : z ≤ w) : inv w ≤ inv z := by
  rcases eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨x, rfl⟩
  · rw [inv_bot_eq]; exact le_top
  · rcases eq_bot_or_eq_top_or_exists_coe w with rfl | rfl | ⟨y, rfl⟩
    exacts [(bot_ne_top (top_le_iff.mp hzw)).elim, le_rfl, (not_top_le_coe y hzw).elim]
  · rcases eq_bot_or_eq_top_or_exists_coe w with rfl | rfl | ⟨y, rfl⟩
    · exact (not_coe_le_bot x hzw).elim
    · rw [inv_top_eq]; exact bot_le
    · rw [inv_coe_eq, inv_coe_eq, coe_le_coe]
      exact InvolutionLattice.inv_antitone (coe_le_coe.mp hzw)

/- Safe global instance: `BZBoundedExt` is a dedicated 1-field wrapper around `WithBotTop` for
this canonical bounded involution structure. -/
/-- Bounded involution lattice structure on `BZBoundedExt K` extending `InvolutionLattice K`. -/
instance instBoundedInvolutionLattice : BoundedInvolutionLattice (BZBoundedExt K) where
  inv := inv
  inv_antitone := inv_antitone
  inv_inv := inv_inv

/-- Involution lattice structure on `BZBoundedExt K`. -/
instance instInvolutionLattice : InvolutionLattice (BZBoundedExt K) :=
  instBoundedInvolutionLattice.toInvolutionLattice

/-- `InvolutionLattice.inv` sends $\bot$ to $\top$ in `BZBoundedExt K`. -/
@[simp, grind =] lemma involution_bot : InvolutionLattice.inv (⊥ : BZBoundedExt K) = ⊤ := rfl

/-- `InvolutionLattice.inv` sends $\top$ to $\bot$ in `BZBoundedExt K`. -/
@[simp, grind =] lemma involution_top : InvolutionLattice.inv (⊤ : BZBoundedExt K) = ⊥ := rfl

/-- Evaluation of `InvolutionLattice.inv` on an interior element `coe x`. -/
@[simp, grind =]
lemma involution_coe (x : K) :
    InvolutionLattice.inv (coe x : BZBoundedExt K) = coe (InvolutionLattice.inv x) := rfl

/-- If `K` satisfies Kleene regularity $\textcircled{k}$, then so does `BZBoundedExt K`. -/
theorem isKleeneRegular_of_isKleeneRegular (hK : InvolutionLattice.IsKleeneRegular K) :
    InvolutionLattice.IsKleeneRegular (BZBoundedExt K) := by
  intro z w
  rcases eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨x, rfl⟩
  · exact bot_le
  · exact bot_le
  · rcases eq_bot_or_eq_top_or_exists_coe w with rfl | rfl | ⟨y, rfl⟩
    · exact le_top
    · exact le_top
    · rw [involution_coe, involution_coe, ← coe_inf, ← coe_sup, coe_le_coe]
      exact hK x y

/-- Construct a `PseudoKleeneAlgebra` on `BZBoundedExt K` from Kleene regularity of `K`. -/
@[expose, instance_reducible]
def pseudoKleeneAlgebraOfIsKleeneRegular (hK : InvolutionLattice.IsKleeneRegular K) :
    PseudoKleeneAlgebra (BZBoundedExt K) :=
  PseudoKleeneAlgebra.ofIsKleeneRegular (isKleeneRegular_of_isKleeneRegular hK)

/-- In `BZBoundedExt K`, only `⊥` and `⊤` satisfy $z \wedge z' = \bot$. -/
theorem eq_bot_or_eq_top_of_inf_inv_eq_bot (z : BZBoundedExt K)
    (h : z ⊓ InvolutionLattice.inv z = ⊥) : z = ⊥ ∨ z = ⊤ := by
  rcases (inf_eq_bot_iff z (InvolutionLattice.inv z)).mp h with hbot | hbot
  exacts [Or.inl hbot, Or.inr (InvolutionLattice.inv_eq_bot_iff.mp hbot)]

/-- When `K` satisfies Kleene regularity $\textcircled{k}$, `BZBoundedExt K` equipped with the
trivial Brouwer complement is an antiortholattice. -/
@[expose, instance_reducible]
noncomputable def antiortholatticeOfIsKleeneRegular
    (hK : InvolutionLattice.IsKleeneRegular K) : Antiortholattice (BZBoundedExt K) :=
  @Antiortholattice.ofTrivialBrouwer (BZBoundedExt K)
    (pseudoKleeneAlgebraOfIsKleeneRegular hK) eq_bot_or_eq_top_of_inf_inv_eq_bot

end BZBoundedExt

end BZBoundedExtInvolution

section BZBoundedExtInstancesAndCongruences

open _root_.Cardinal

namespace BZBoundedExt

variable {K : Type*}

/-- `BZBoundedExt K` is a De Morgan algebra whenever `K` is a De Morgan algebra. -/
instance instDeMorganAlgebra [InvolutionLattice.DeMorganAlgebra K] :
    InvolutionLattice.DeMorganAlgebra (BZBoundedExt K) where
  le_sup_inf x y z := DistribLattice.le_sup_inf x y z

/-- If `K` is a pseudo-Kleene algebra, then `BZBoundedExt K` is a pseudo-Kleene algebra. -/
instance instPseudoKleeneAlgebra [PseudoKleeneAlgebra K] :
    PseudoKleeneAlgebra (BZBoundedExt K) :=
  pseudoKleeneAlgebraOfIsKleeneRegular (PseudoKleeneAlgebra.isKleeneRegular K)

/-- If `K` is a Kleene lattice, then `BZBoundedExt K` is a Kleene lattice. -/
instance instKleeneLattice [KleeneLattice K] : KleeneLattice (BZBoundedExt K) where
  le_sup_inf x y z := DistribLattice.le_sup_inf x y z

/- Safe global instance: `BZBoundedExt K` is dedicated to the trivial-Brouwer-complement
antiortholattice structure extending a pseudo-Kleene algebra `K`. -/
/-- When `K` is a pseudo-Kleene algebra, `BZBoundedExt K` with the trivial Brouwer complement is an
antiortholattice. -/
noncomputable instance instAntiortholattice [PseudoKleeneAlgebra K] :
    Antiortholattice (BZBoundedExt K) :=
  Antiortholattice.ofTrivialBrouwer eq_bot_or_eq_top_of_inf_inv_eq_bot

/-- `BZBoundedExt K` satisfies the antiortholattice property `IsAntiortholattice`. -/
theorem isAntiortholattice [PseudoKleeneAlgebra K] : IsAntiortholattice (BZBoundedExt K) :=
  Antiortholattice.isAntiortholattice (BZBoundedExt K)

/-- Every interior element `BZBoundedExt.coe x` of `BZBoundedExt K` has trivial Brouwer complement
`⊥`. -/
@[simp, grind =]
theorem brouwer_coe [PseudoKleeneAlgebra K] (x : K) :
    BZLattice.brouwer (coe x : BZBoundedExt K) = ⊥ :=
  Antiortholattice.brouwer_eq_bot_of_ne_bot (coe_ne_bot x)

/-- Lifting a lattice congruence `c : LatticeCon K` to a $01$-separating lattice congruence on
`BZBoundedExt K` via `WithBotTop.liftCon`. -/
@[expose]
def liftCon [Lattice K] (c : LatticeCon K) : LatticeCon (BZBoundedExt K) where
  r z w := WithBotTop.liftCon c z.toWithBotTop w.toWithBotTop
  iseqv :=
    { refl := fun z ↦ (WithBotTop.liftCon c).refl z.toWithBotTop
      symm := fun h ↦ (WithBotTop.liftCon c).symm h
      trans := fun h₁ h₂ ↦ (WithBotTop.liftCon c).trans h₁ h₂ }
  inf h₁ h₂ := (WithBotTop.liftCon c).inf h₁ h₂
  sup h₁ h₂ := (WithBotTop.liftCon c).sup h₁ h₂

/-- Definitional characterization of the underlying relation of `BZBoundedExt.liftCon`. -/
lemma liftCon_def [Lattice K] (c : LatticeCon K) :
    (liftCon c).r = fun z w ↦ WithBotTop.liftCon c z.toWithBotTop w.toWithBotTop := rfl

/-- Evaluation of `BZBoundedExt.liftCon` on a pair of elements. -/
@[simp, grind =]
lemma liftCon_rel [Lattice K] (c : LatticeCon K) (z w : BZBoundedExt K) :
    liftCon c z w ↔ WithBotTop.liftCon c z.toWithBotTop w.toWithBotTop := Iff.rfl

/-- Restricting a lattice congruence on `BZBoundedExt K` along `BZBoundedExt.coe` to `K`. -/
@[expose]
def restrictCon [Lattice K] (θ : LatticeCon (BZBoundedExt K)) : LatticeCon K where
  r x y := θ (coe x) (coe y)
  iseqv := ⟨fun x ↦ θ.refl (coe x), fun h ↦ θ.symm h, fun h₁ h₂ ↦ θ.trans h₁ h₂⟩
  inf h₁ h₂ := by rw [coe_inf, coe_inf]; exact θ.inf h₁ h₂
  sup h₁ h₂ := by rw [coe_sup, coe_sup]; exact θ.sup h₁ h₂

/-- Definitional characterization of the underlying relation of `BZBoundedExt.restrictCon`. -/
lemma restrictCon_def [Lattice K] (θ : LatticeCon (BZBoundedExt K)) :
    (restrictCon θ).r = fun x y ↦ θ (coe x) (coe y) := rfl

/-- Evaluation of `BZBoundedExt.restrictCon` on a pair of elements. -/
@[simp, grind =]
lemma restrictCon_rel [Lattice K] (θ : LatticeCon (BZBoundedExt K)) (x y : K) :
    restrictCon θ x y ↔ θ (coe x) (coe y) := Iff.rfl

/-- Lifting an involution lattice congruence `c : InvLatticeCon K` to a $01$-separating involution
congruence on `BZBoundedExt K`. -/
@[expose]
def liftInvCon [InvolutionLattice K] (c : InvLatticeCon K) : InvLatticeCon (BZBoundedExt K) where
  toLatticeCon := liftCon c.toLatticeCon
  inv' {z w} h := by
    rcases eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨x, rfl⟩ <;>
      rcases eq_bot_or_eq_top_or_exists_coe w with rfl | rfl | ⟨y, rfl⟩
    exacts [trivial, False.elim h, False.elim h, False.elim h, trivial, False.elim h,
      False.elim h, False.elim h, c.map_inv h]

/-- The underlying lattice congruence of `BZBoundedExt.liftInvCon c` is `liftCon c.toLatticeCon`.
-/
@[simp, grind =]
lemma toLatticeCon_liftInvCon [InvolutionLattice K] (c : InvLatticeCon K) :
    (liftInvCon c).toLatticeCon = liftCon c.toLatticeCon := rfl

/-- On interior elements, `BZBoundedExt.liftInvCon c` agrees with `c`. -/
@[simp, grind =]
lemma liftInvCon_coe_coe [InvolutionLattice K] (c : InvLatticeCon K) (x y : K) :
    liftInvCon c (coe x) (coe y) ↔ c x y := Iff.rfl

/-- `BZBoundedExt.liftInvCon c` relates $\bot$ only to $\bot$. -/
@[simp, grind =]
lemma liftInvCon_bot_iff [InvolutionLattice K] (c : InvLatticeCon K) (z : BZBoundedExt K) :
    liftInvCon c ⊥ z ↔ z = ⊥ :=
  (WithBotTop.liftCon_bot_iff c.toLatticeCon z.toWithBotTop).trans BZBoundedExt.ext_iff.symm

/-- `BZBoundedExt.liftInvCon c` relates $\top$ only to $\top$. -/
@[simp, grind =]
lemma liftInvCon_top_iff [InvolutionLattice K] (c : InvLatticeCon K) (z : BZBoundedExt K) :
    liftInvCon c ⊤ z ↔ z = ⊤ :=
  (WithBotTop.liftCon_top_iff c.toLatticeCon z.toWithBotTop).trans BZBoundedExt.ext_iff.symm

/-- Every lifted involution congruence `BZBoundedExt.liftInvCon c` is $01$-separating. -/
theorem isZeroOneCon_liftInvCon [InvolutionLattice K] (c : InvLatticeCon K) :
    (liftInvCon c).IsZeroOneCon :=
  ⟨fun z h ↦ (liftInvCon_bot_iff c z).mp h, fun z h ↦ (liftInvCon_top_iff c z).mp h⟩

/-- Every lifted involution congruence `BZBoundedExt.liftInvCon c` is $0$-separating. -/
theorem isZeroCon_liftInvCon [InvolutionLattice K] (c : InvLatticeCon K) :
    (liftInvCon c).IsZeroCon :=
  (isZeroOneCon_liftInvCon c).1

/-- Restricting an involution congruence on `BZBoundedExt K` along `BZBoundedExt.coe` to `K`. -/
@[expose]
def restrictInvCon [InvolutionLattice K] (θ : InvLatticeCon (BZBoundedExt K)) :
    InvLatticeCon K where
  toLatticeCon := restrictCon θ.toLatticeCon
  inv' {x y} h := by
    have h' : θ (InvolutionLattice.inv (coe x)) (InvolutionLattice.inv (coe y)) := θ.map_inv h
    rwa [involution_coe, involution_coe] at h'

/-- The underlying lattice congruence of `restrictInvCon θ` is `restrictCon θ.toLatticeCon`. -/
@[simp, grind =]
lemma toLatticeCon_restrictInvCon [InvolutionLattice K] (θ : InvLatticeCon (BZBoundedExt K)) :
    (restrictInvCon θ).toLatticeCon = restrictCon θ.toLatticeCon := rfl

/-- Evaluation of `BZBoundedExt.restrictInvCon` on a pair of elements of `K`. -/
@[simp, grind =]
lemma restrictInvCon_rel [InvolutionLattice K] (θ : InvLatticeCon (BZBoundedExt K)) (x y : K) :
    restrictInvCon θ x y ↔ θ (coe x) (coe y) := Iff.rfl

/-- Restricting the lifted involution congruence `BZBoundedExt.liftInvCon c` along
`BZBoundedExt.coe` recovers `c`. -/
@[simp, grind =]
lemma restrictInvCon_liftInvCon [InvolutionLattice K] (c : InvLatticeCon K) :
    restrictInvCon (liftInvCon c) = c := by ext x y; rfl

/-- Every $0$-separating involution congruence `θ` on `BZBoundedExt K` equals the lift of its
interior restriction `BZBoundedExt.restrictInvCon θ`. -/
lemma liftInvCon_restrictInvCon [InvolutionLattice K] {θ : InvLatticeCon (BZBoundedExt K)}
    (hθ : θ.IsZeroCon) : liftInvCon (restrictInvCon θ) = θ := by
  have hθ01 : θ.IsZeroOneCon := (InvLatticeCon.isZeroOneCon_iff_isZeroCon θ).mpr hθ
  apply InvLatticeCon.toLatticeCon_injective
  ext z w
  rcases eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨x, rfl⟩ <;>
    rcases eq_bot_or_eq_top_or_exists_coe w with rfl | rfl | ⟨y, rfl⟩
  exacts [iff_of_true trivial (θ.refl ⊥),
    iff_of_false id fun h ↦ bot_ne_top (hθ01.1 ⊤ h).symm,
    iff_of_false id fun h ↦ coe_ne_bot y (hθ01.1 (coe y) h),
    iff_of_false id fun h ↦ bot_ne_top (hθ01.1 ⊤ (θ.symm h)).symm,
    iff_of_true trivial (θ.refl ⊤),
    iff_of_false id fun h ↦ coe_ne_top y (hθ01.2 (coe y) h),
    iff_of_false id fun h ↦ coe_ne_bot x (hθ01.1 (coe x) (θ.symm h)),
    iff_of_false id fun h ↦ coe_ne_top x (hθ01.2 (coe x) (θ.symm h)),
    Iff.rfl]

variable (K) in
/-- Canonical order isomorphism $\mathrm{Con}_{\mathbb{IL}}(K) \simeq_o
\mathrm{Con}_{\mathbb{IL}, 0}(\mathrm{B}(K))$ between involution congruences of `K` and
$0$-separating involution congruences of `BZBoundedExt K`. -/
@[expose]
def invConZeroOrderIso [InvolutionLattice K] :
    InvLatticeCon K ≃o {c : InvLatticeCon (BZBoundedExt K) // c.IsZeroCon} where
  toFun c := ⟨liftInvCon c, isZeroCon_liftInvCon c⟩
  invFun θ := restrictInvCon θ.1
  left_inv := restrictInvCon_liftInvCon
  right_inv θ := Subtype.ext (liftInvCon_restrictInvCon θ.2)
  map_rel_iff' {c₁ c₂} := by
    refine ⟨fun h x y hxy ↦ @h (coe x) (coe y) hxy, fun h z w hzw ↦ ?_⟩
    change liftInvCon c₁ z w at hzw
    change liftInvCon c₂ z w
    rcases eq_bot_or_eq_top_or_exists_coe z with rfl | rfl | ⟨x, rfl⟩
    · rw [liftInvCon_bot_iff] at hzw ⊢; exact hzw
    · rw [liftInvCon_top_iff] at hzw ⊢; exact hzw
    · rcases eq_bot_or_eq_top_or_exists_coe w with rfl | rfl | ⟨y, rfl⟩
      · exact False.elim
          (coe_ne_bot x ((liftInvCon_bot_iff c₁ (coe x)).mp ((liftInvCon c₁).symm hzw)))
      · exact False.elim
          (coe_ne_top x ((liftInvCon_top_iff c₁ (coe x)).mp ((liftInvCon c₁).symm hzw)))
      · exact h hzw

/-- The underlying involution congruence of `BZBoundedExt.invConZeroOrderIso K c` is
`liftInvCon c`. -/
@[simp, grind =]
lemma invConZeroOrderIso_apply_coe [InvolutionLattice K] (c : InvLatticeCon K) :
    (invConZeroOrderIso K c : InvLatticeCon (BZBoundedExt K)) = liftInvCon c := rfl

/-- Evaluation of the inverse of `BZBoundedExt.invConZeroOrderIso`. -/
@[simp, grind =]
lemma invConZeroOrderIso_symm_apply [InvolutionLattice K]
    (θ : {c : InvLatticeCon (BZBoundedExt K) // c.IsZeroCon}) :
    (invConZeroOrderIso K).symm θ = restrictInvCon θ.1 := rfl

variable (K) in
/-- Canonical order isomorphism $\mathrm{Con}_{\mathbb{BZL}}(\mathrm{B}(K)) \simeq_o
\mathrm{WithTop}(\mathrm{Con}_{\mathbb{IL}}(K))$ for any pseudo-Kleene algebra `K`. -/
@[expose]
noncomputable def bzConOrderIso [PseudoKleeneAlgebra K] :
    BZLatticeCon (BZBoundedExt K) ≃o WithTop (InvLatticeCon K) :=
  (Antiortholattice.bzLatticeConOrderIso (BZBoundedExt K)).trans
    (OrderIso.withTopCongr (invConZeroOrderIso K).symm)

variable (K) in
/-- Definitional unfolding of `BZBoundedExt.bzConOrderIso`. -/
lemma bzConOrderIso_def [PseudoKleeneAlgebra K] :
    bzConOrderIso K =
      (Antiortholattice.bzLatticeConOrderIso (BZBoundedExt K)).trans
        (OrderIso.withTopCongr (invConZeroOrderIso K).symm) := rfl

/-- `BZBoundedExt.bzConOrderIso` sends $\top$ to $\top$. -/
@[grind =]
lemma bzConOrderIso_top [PseudoKleeneAlgebra K] : bzConOrderIso K ⊤ = ⊤ := map_top _

/-- The inverse of `BZBoundedExt.bzConOrderIso` sends $\top$ to $\top$. -/
@[grind =]
lemma bzConOrderIso_symm_top [PseudoKleeneAlgebra K] : (bzConOrderIso K).symm ⊤ = ⊤ := map_top _

/-- Evaluation of the inverse of `BZBoundedExt.bzConOrderIso` on a coerced involution congruence.
-/
@[simp, grind =]
lemma bzConOrderIso_symm_coe [PseudoKleeneAlgebra K] (c : InvLatticeCon K) :
    (bzConOrderIso K).symm (c : WithTop (InvLatticeCon K)) =
      Antiortholattice.bzLatticeConOfIsZeroCon (liftInvCon c) (isZeroCon_liftInvCon c) := by
  simp [bzConOrderIso, ← OrderIso.withTopCongr_symm]

variable (K) in
/-- Composed canonical order isomorphism $\mathrm{Con}_{\mathbb{BZL}}(\mathrm{B}(K)) \simeq_o
\mathrm{Con}_{\mathbb{IL}}(K) \oplus \mathcal{L}_2$ identifying Brouwer–Zadeh congruences of
`BZBoundedExt K` with the glued ordinal sum `OrdinalSum (InvLatticeCon K) Bool`. -/
@[expose]
noncomputable def bzConOrderIsoOrdinalSum [PseudoKleeneAlgebra K] :
    BZLatticeCon (BZBoundedExt K) ≃o _root_.OrdinalSum (InvLatticeCon K) Bool :=
  (bzConOrderIso K).trans (_root_.OrdinalSum.withTopOrderIsoBool (InvLatticeCon K))

variable (K) in
/-- Definitional unfolding of `BZBoundedExt.bzConOrderIsoOrdinalSum`. -/
lemma bzConOrderIsoOrdinalSum_def [PseudoKleeneAlgebra K] :
    bzConOrderIsoOrdinalSum K =
      (bzConOrderIso K).trans (_root_.OrdinalSum.withTopOrderIsoBool (InvLatticeCon K)) := rfl

/-- `BZBoundedExt.bzConOrderIsoOrdinalSum` sends $\top$ to `OrdinalSum.inr true`. -/
@[grind =]
lemma bzConOrderIsoOrdinalSum_top [PseudoKleeneAlgebra K] :
    bzConOrderIsoOrdinalSum K ⊤ = _root_.OrdinalSum.inr true := by simp [bzConOrderIsoOrdinalSum]

/-- Evaluation of the inverse of `BZBoundedExt.bzConOrderIsoOrdinalSum` on `OrdinalSum.inl c`. -/
@[simp, grind =]
lemma bzConOrderIsoOrdinalSum_symm_inl [PseudoKleeneAlgebra K] (c : InvLatticeCon K) :
    (bzConOrderIsoOrdinalSum K).symm (_root_.OrdinalSum.inl c) =
      Antiortholattice.bzLatticeConOfIsZeroCon (liftInvCon c) (isZeroCon_liftInvCon c) := by
  simp [bzConOrderIsoOrdinalSum]

/-- The inverse of `BZBoundedExt.bzConOrderIsoOrdinalSum` sends `OrdinalSum.inr true` to $\top$. -/
@[simp, grind =]
lemma bzConOrderIsoOrdinalSum_symm_inr_true [PseudoKleeneAlgebra K] :
    (bzConOrderIsoOrdinalSum K).symm (_root_.OrdinalSum.inr true) = ⊤ := by
  simp [bzConOrderIsoOrdinalSum]

end BZBoundedExt

/-- For any involution lattice `K`,
`#{c : InvLatticeCon (BZBoundedExt K) // c.IsZeroCon} = #(InvLatticeCon K)`. -/
theorem mk_invConZero_bzBoundedExt (K : Type*) [InvolutionLattice K] :
    #{c : InvLatticeCon (BZBoundedExt K) // c.IsZeroCon} = #(InvLatticeCon K) :=
  Cardinal.mk_congr (BZBoundedExt.invConZeroOrderIso K).symm.toEquiv

/-- For any pseudo-Kleene algebra `K`,
`#(BZLatticeCon (BZBoundedExt K)) = #(InvLatticeCon K) + 1`. -/
theorem mk_bzLatticeCon_bzBoundedExt (K : Type*) [PseudoKleeneAlgebra K] :
    #(BZLatticeCon (BZBoundedExt K)) = #(InvLatticeCon K) + 1 := by
  rw [Cardinal.mk_congr (BZBoundedExt.bzConOrderIso K).toEquiv]
  exact Cardinal.mk_option

end BZBoundedExtInstancesAndCongruences

section OrdinalSumSelfDualPartialOrder

open OrderDual

namespace OrdinalSum

open _root_.OrdinalSum

variable {L : Type*} [PartialOrder L] [OrderTop L]

/-- Pre-involution on `L ⊕ Lᵒᵈ` swapping `Sum.inl a` and `Sum.inr (toDual a)`. -/
@[expose]
def preSelfDualInv : L ⊕ Lᵒᵈ → _root_.OrdinalSum L Lᵒᵈ
  | Sum.inl a => inr (toDual a)
  | Sum.inr b => inl (ofDual b)

/-- Evaluation of `OrdinalSum.preSelfDualInv` on a lower-summand element `Sum.inl a`. -/
@[simp, grind =]
lemma preSelfDualInv_inl (a : L) : preSelfDualInv (Sum.inl a : L ⊕ Lᵒᵈ) = inr (toDual a) := rfl

/-- Evaluation of `OrdinalSum.preSelfDualInv` on an upper-summand element `Sum.inr b`. -/
@[simp, grind =]
lemma preSelfDualInv_inr (b : Lᵒᵈ) : preSelfDualInv (Sum.inr b : L ⊕ Lᵒᵈ) = inl (ofDual b) := rfl

/-- The reflection pre-involution `OrdinalSum.preSelfDualInv` respects `OrdinalSum.GlueRel`. -/
lemma preSelfDualInv_respects_glueRel {x y : L ⊕ Lᵒᵈ} (h : GlueRel x y) :
    preSelfDualInv x = preSelfDualInv y := by
  rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
  · exact congr_arg (fun a ↦ inr (toDual a)) h
  · rcases h with ⟨rfl, rfl⟩; exact inl_top_eq_inr_bot.symm
  · rcases h with ⟨rfl, rfl⟩; exact inl_top_eq_inr_bot
  · exact congr_arg (fun b ↦ inl (ofDual b)) h

/-- The canonical order-reversing involution on the self-dual glued ordinal sum `OrdinalSum L Lᵒᵈ`
($L \oplus L^d$) swapping `inl a` and `inr (toDual a)`. -/
@[expose]
def selfDualInv (z : _root_.OrdinalSum L Lᵒᵈ) : _root_.OrdinalSum L Lᵒᵈ :=
  Quotient.lift preSelfDualInv (fun _ _ h ↦ preSelfDualInv_respects_glueRel h) z

/-- Definitional unfolding of `OrdinalSum.selfDualInv`. -/
lemma selfDualInv_def (z : _root_.OrdinalSum L Lᵒᵈ) :
    selfDualInv z =
      Quotient.lift preSelfDualInv (fun _ _ h ↦ preSelfDualInv_respects_glueRel h) z := rfl

/-- Evaluation of `OrdinalSum.selfDualInv` on a lower-summand element `OrdinalSum.inl a`. -/
@[simp, grind =]
lemma selfDualInv_inl (a : L) :
    selfDualInv (inl a : _root_.OrdinalSum L Lᵒᵈ) = inr (toDual a) := rfl

/-- Evaluation of `OrdinalSum.selfDualInv` on an upper-summand element `OrdinalSum.inr b`. -/
@[simp, grind =]
lemma selfDualInv_inr (b : Lᵒᵈ) :
    selfDualInv (inr b : _root_.OrdinalSum L Lᵒᵈ) = inl (ofDual b) := rfl

/-- The reflection map `OrdinalSum.selfDualInv` on `OrdinalSum L Lᵒᵈ` is involutive. -/
@[simp, grind =]
lemma selfDualInv_selfDualInv (z : _root_.OrdinalSum L Lᵒᵈ) : selfDualInv (selfDualInv z) = z := by
  rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rfl

/-- The reflection map `OrdinalSum.selfDualInv` on `OrdinalSum L Lᵒᵈ` is order-reversing. -/
lemma selfDualInv_antitone ⦃z w : _root_.OrdinalSum L Lᵒᵈ⦄ (hzw : z ≤ w) :
    selfDualInv w ≤ selfDualInv z := by
  rcases eq_inl_or_eq_inr z with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
    rcases eq_inl_or_eq_inr w with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
  · exact inr_le_inr.mpr (toDual_le_toDual.mpr (inl_le_inl.mp hzw))
  · exact inl_le_inr (ofDual b₂) (toDual a₁)
  · rcases inr_le_inl_iff.mp hzw with ⟨rfl, rfl⟩
    rw [selfDualInv_inl, selfDualInv_inr]
    exact (_root_.OrdinalSum.inl_top_eq_inr_bot (L := L) (M := Lᵒᵈ)).symm.le
  · exact inl_le_inl.mpr (ofDual_le_ofDual.mpr (inr_le_inr.mp hzw))

end OrdinalSum

end OrdinalSumSelfDualPartialOrder

section OrdinalSumSelfDualLattice

open OrderDual

namespace OrdinalSum

open _root_.OrdinalSum

variable {L : Type*} [Lattice L] [OrderTop L]

/- Safe global instance: canonical reflection involution on `OrdinalSum L Lᵒᵈ`. -/
/-- Involution lattice structure on the self-dual glued ordinal sum `OrdinalSum L Lᵒᵈ`
($L \oplus L^d$). -/
instance instInvolutionLatticeSelfDual : InvolutionLattice (_root_.OrdinalSum L Lᵒᵈ) where
  inv := selfDualInv
  inv_antitone := selfDualInv_antitone
  inv_inv := selfDualInv_selfDualInv

/-- Evaluation of `InvolutionLattice.inv` on `OrdinalSum.inl a` in `OrdinalSum L Lᵒᵈ`. -/
@[simp, grind =] lemma involution_inl (a : L) :
    InvolutionLattice.inv (inl a : _root_.OrdinalSum L Lᵒᵈ) = inr (toDual a) := rfl

/-- Evaluation of `InvolutionLattice.inv` on `OrdinalSum.inr b` in `OrdinalSum L Lᵒᵈ`. -/
@[simp, grind =] lemma involution_inr (b : Lᵒᵈ) :
    InvolutionLattice.inv (inr b : _root_.OrdinalSum L Lᵒᵈ) = inl (ofDual b) := rfl

/-- In `OrdinalSum L Lᵒᵈ`, every element `z` satisfies `z ⊓ z' ≤ inl ⊤`. -/
lemma inf_inv_le_inl_top (z : _root_.OrdinalSum L Lᵒᵈ) :
    z ⊓ InvolutionLattice.inv z ≤ (inl ⊤ : _root_.OrdinalSum L Lᵒᵈ) := by
  rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [involution_inl, inl_inf_inr, inl_le_inl]; exact le_top
  · rw [involution_inr, inr_inf_inl, inl_le_inl]; exact le_top

/-- In `OrdinalSum L Lᵒᵈ`, every element `w` satisfies `inl ⊤ ≤ w ⊔ w'`. -/
lemma inl_top_le_sup_inv (w : _root_.OrdinalSum L Lᵒᵈ) :
    (inl ⊤ : _root_.OrdinalSum L Lᵒᵈ) ≤ w ⊔ InvolutionLattice.inv w := by
  rcases eq_inl_or_eq_inr w with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [involution_inl, inl_sup_inr]; exact inl_le_inr ⊤ (toDual a)
  · rw [involution_inr, inr_sup_inl]; exact inl_le_inr ⊤ b

/-- For any lattice `L` with top, `OrdinalSum L Lᵒᵈ` satisfies Kleene regularity
$\textcircled{k}$. -/
theorem isKleeneRegular_selfDual :
    InvolutionLattice.IsKleeneRegular (_root_.OrdinalSum L Lᵒᵈ) :=
  fun z w ↦ le_trans (inf_inv_le_inl_top z) (inl_top_le_sup_inv w)

/-- Lifting a lattice congruence `α : LatticeCon L` to an involution congruence
$\alpha \oplus \alpha^d$ on `OrdinalSum L Lᵒᵈ`. -/
@[expose]
def selfDualCon (α : LatticeCon L) : InvLatticeCon (_root_.OrdinalSum L Lᵒᵈ) where
  toLatticeCon := conSum α ((LatticeCon.dualOrderIso L).symm α)
  inv' {z w} h := by
    rcases eq_inl_or_eq_inr z with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
      rcases eq_inl_or_eq_inr w with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
    all_goals exact h

/-- The underlying lattice congruence of `OrdinalSum.selfDualCon α`. -/
@[simp, grind =]
lemma toLatticeCon_selfDualCon (α : LatticeCon L) :
    (selfDualCon α).toLatticeCon = conSum α ((LatticeCon.dualOrderIso L).symm α) := rfl

/-- Evaluation of `OrdinalSum.selfDualCon α` on two lower-summand elements. -/
@[simp, grind =]
lemma selfDualCon_inl_inl (α : LatticeCon L) (a₁ a₂ : L) :
    selfDualCon α (inl a₁) (inl a₂) ↔ α a₁ a₂ := Iff.rfl

/-- Evaluation of `OrdinalSum.selfDualCon α` on two upper-summand elements. -/
@[simp, grind =]
lemma selfDualCon_inr_inr (α : LatticeCon L) (b₁ b₂ : Lᵒᵈ) :
    selfDualCon α (inr b₁) (inr b₂) ↔ α (ofDual b₁) (ofDual b₂) := Iff.rfl

/-- Evaluation of `OrdinalSum.selfDualCon α` on a lower-summand and an upper-summand element. -/
@[simp, grind =]
lemma selfDualCon_inl_inr (α : LatticeCon L) (a : L) (b : Lᵒᵈ) :
    selfDualCon α (inl a) (inr b) ↔ α a ⊤ ∧ α ⊤ (ofDual b) := Iff.rfl

/-- Evaluation of `OrdinalSum.selfDualCon α` on an upper-summand and a lower-summand element. -/
@[simp, grind =]
lemma selfDualCon_inr_inl (α : LatticeCon L) (b : Lᵒᵈ) (a : L) :
    selfDualCon α (inr b) (inl a) ↔ α (ofDual b) ⊤ ∧ α ⊤ a := Iff.rfl

/-- Restricting the lifted involution congruence `OrdinalSum.selfDualCon α` to the lower summand
`L` recovers `α`. -/
lemma restrictConLeft_selfDualCon (α : LatticeCon L) :
    restrictConLeft (selfDualCon α).toLatticeCon = α :=
  restrictConLeft_conSum α ((LatticeCon.dualOrderIso L).symm α)

/-- For any involution congruence `θ` on `OrdinalSum L Lᵒᵈ`, its restriction to the upper summand
`Lᵒᵈ` is the order dual of its restriction to the lower summand `L`. -/
lemma restrictConRight_invLatticeCon (θ : InvLatticeCon (_root_.OrdinalSum L Lᵒᵈ)) :
    restrictConRight θ.toLatticeCon =
      (LatticeCon.dualOrderIso L).symm (restrictConLeft θ.toLatticeCon) := by
  ext b₁ b₂; exact ⟨fun h ↦ θ.map_inv h, fun h ↦ θ.map_inv h⟩

/-- Every involution congruence `θ` on `OrdinalSum L Lᵒᵈ` equals `OrdinalSum.selfDualCon` of its
lower-summand restriction `OrdinalSum.restrictConLeft θ.toLatticeCon`. -/
@[simp, grind =]
lemma selfDualCon_restrictConLeft (θ : InvLatticeCon (_root_.OrdinalSum L Lᵒᵈ)) :
    selfDualCon (restrictConLeft θ.toLatticeCon) = θ := by
  apply InvLatticeCon.toLatticeCon_injective
  rw [toLatticeCon_selfDualCon, ← restrictConRight_invLatticeCon θ, conSum_restrictCon]

variable (L) in
/-- Canonical order isomorphism $\mathrm{Con}(L) \simeq_o \mathrm{Con}_{\mathbb{IL}}(L \oplus L^d)$
between lattice congruences of `L` and involution congruences of `OrdinalSum L Lᵒᵈ`. -/
@[expose]
def invConOrderIso : LatticeCon L ≃o InvLatticeCon (_root_.OrdinalSum L Lᵒᵈ) where
  toFun := selfDualCon
  invFun θ := restrictConLeft θ.toLatticeCon
  left_inv := restrictConLeft_selfDualCon
  right_inv := selfDualCon_restrictConLeft
  map_rel_iff' {α₁ α₂} := by
    refine ⟨fun h a₁ a₂ ha ↦ @h (inl a₁) (inl a₂) ha, fun h z w hzw ↦ ?_⟩
    rcases eq_inl_or_eq_inr z with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
      rcases eq_inl_or_eq_inr w with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
    exacts [h hzw, ⟨h hzw.1, h hzw.2⟩, ⟨h hzw.1, h hzw.2⟩, h hzw]

variable (L) in
/-- The underlying function of `OrdinalSum.invConOrderIso` is `OrdinalSum.selfDualCon`. -/
lemma invConOrderIso_def :
    (invConOrderIso L : LatticeCon L → InvLatticeCon (_root_.OrdinalSum L Lᵒᵈ)) =
      selfDualCon := rfl

/-- Evaluation of `OrdinalSum.invConOrderIso` on a lattice congruence of `L`. -/
@[simp, grind =] lemma invConOrderIso_apply (α : LatticeCon L) :
    invConOrderIso L α = selfDualCon α := rfl

/-- Evaluation of the inverse of `OrdinalSum.invConOrderIso` on an involution congruence. -/
@[simp, grind =] lemma invConOrderIso_symm_apply (θ : InvLatticeCon (_root_.OrdinalSum L Lᵒᵈ)) :
    (invConOrderIso L).symm θ = restrictConLeft θ.toLatticeCon := rfl

end OrdinalSum

end OrdinalSumSelfDualLattice

section OrdinalSumSelfDualBoundedLattice

open _root_.Cardinal OrderDual

namespace OrdinalSum

open _root_.OrdinalSum

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Bounded involution lattice structure on `OrdinalSum L Lᵒᵈ` for a bounded lattice `L`. -/
instance instBoundedInvolutionLatticeSelfDual :
    BoundedInvolutionLattice (_root_.OrdinalSum L Lᵒᵈ) where
  inv := selfDualInv
  inv_antitone := selfDualInv_antitone
  inv_inv := selfDualInv_selfDualInv

/-- For any bounded lattice `L`, `OrdinalSum L Lᵒᵈ` is a pseudo-Kleene algebra. -/
instance instPseudoKleeneAlgebraSelfDual : PseudoKleeneAlgebra (_root_.OrdinalSum L Lᵒᵈ) :=
  PseudoKleeneAlgebra.ofIsKleeneRegular isKleeneRegular_selfDual

/-- In `OrdinalSum L Lᵒᵈ`, only `⊥` and `⊤` satisfy $z \wedge z' = \bot$. -/
theorem eq_bot_or_eq_top_of_inf_inv_eq_bot_selfDual (z : _root_.OrdinalSum L Lᵒᵈ)
    (h : z ⊓ InvolutionLattice.inv z = ⊥) : z = ⊥ ∨ z = ⊤ := by
  rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · left; rwa [involution_inl, inl_inf_inr] at h
  · right
    rw [involution_inr, inr_inf_inl, bot_eq_inl, inl_inj] at h
    rw [top_eq_inr, inr_inj]
    exact ofDual.injective h

/- Safe global instance: `OrdinalSum L Lᵒᵈ` carries a unique BZ-lattice structure, which is the
trivial-Brouwer-complement antiortholattice structure. -/
/-- For any bounded lattice `L`, `OrdinalSum L Lᵒᵈ` equipped with the trivial Brouwer complement is
an antiortholattice. -/
noncomputable instance instAntiortholatticeSelfDual : Antiortholattice (_root_.OrdinalSum L Lᵒᵈ) :=
  Antiortholattice.ofTrivialBrouwer eq_bot_or_eq_top_of_inf_inv_eq_bot_selfDual

/-- `OrdinalSum L Lᵒᵈ` satisfies the antiortholattice property `IsAntiortholattice`. -/
theorem isAntiortholattice_selfDual : IsAntiortholattice (_root_.OrdinalSum L Lᵒᵈ) :=
  Antiortholattice.isAntiortholattice (_root_.OrdinalSum L Lᵒᵈ)

/-- If `L` is nontrivial, then `OrdinalSum L Lᵒᵈ` is nontrivial. -/
instance instNontrivialSelfDual [Nontrivial L] : Nontrivial (_root_.OrdinalSum L Lᵒᵈ) :=
  inl_injective.nontrivial

/-- `selfDualCon α` is $0$-separating on `OrdinalSum L Lᵒᵈ` if and only if `α` is $0$-separating
on `L`. -/
theorem isZeroCon_selfDualCon_iff {α : LatticeCon L} :
    (selfDualCon α).IsZeroCon ↔ α.IsZeroCon := by
  constructor
  · intro h x hx
    have hbot : selfDualCon α ⊥ (inl x) := by rw [bot_eq_inl]; exact hx
    have heq := h (inl x) hbot
    rwa [bot_eq_inl, inl_inj] at heq
  · intro h z hz
    rw [bot_eq_inl] at hz ⊢
    rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact congr_arg inl (h a hz)
    · rcases hz with ⟨hbot_top, _⟩
      have htop_eq_bot : (⊤ : L) = ⊥ := h ⊤ hbot_top
      have hb_eq : ofDual b = ⊤ := le_antisymm le_top (htop_eq_bot.symm ▸ bot_le)
      have hb : b = ⊥ := ofDual.injective hb_eq
      rw [hb, ← inl_top_eq_inr_bot, htop_eq_bot]

/-- Restricting a $0$-separating involution congruence on `OrdinalSum L Lᵒᵈ` to the lower summand
`L` yields a $0$-separating lattice congruence on `L`. -/
lemma isZeroCon_restrictConLeft {θ : InvLatticeCon (_root_.OrdinalSum L Lᵒᵈ)} (hθ : θ.IsZeroCon) :
    (restrictConLeft θ.toLatticeCon).IsZeroCon := by
  rwa [← isZeroCon_selfDualCon_iff, selfDualCon_restrictConLeft]

variable (L) in
/-- Canonical order isomorphism $\mathrm{Con}_0(L) \simeq_o
\mathrm{Con}_{\mathbb{IL}, 0}(L \oplus L^d)$ between $0$-congruences of `L` and $0$-separating
involution congruences of `OrdinalSum L Lᵒᵈ`. -/
@[expose]
def invConZeroOrderIso : {c : LatticeCon L // c.IsZeroCon} ≃o
      {c : InvLatticeCon (_root_.OrdinalSum L Lᵒᵈ) // c.IsZeroCon} where
  toFun c := ⟨selfDualCon c.1, isZeroCon_selfDualCon_iff.mpr c.2⟩
  invFun θ := ⟨restrictConLeft θ.1.toLatticeCon, isZeroCon_restrictConLeft θ.2⟩
  left_inv c := Subtype.ext (restrictConLeft_selfDualCon c.1)
  right_inv θ := Subtype.ext (selfDualCon_restrictConLeft θ.1)
  map_rel_iff' := (invConOrderIso L).map_rel_iff'

/-- The underlying involution congruence of `OrdinalSum.invConZeroOrderIso L c` is
`selfDualCon c.1`. -/
@[simp, grind =]
lemma invConZeroOrderIso_apply_coe (c : {c : LatticeCon L // c.IsZeroCon}) :
    (invConZeroOrderIso L c : InvLatticeCon (_root_.OrdinalSum L Lᵒᵈ)) = selfDualCon c.1 := rfl

/-- The underlying lattice congruence of `(OrdinalSum.invConZeroOrderIso L).symm θ` is
`restrictConLeft θ.1.toLatticeCon`. -/
@[simp, grind =]
lemma invConZeroOrderIso_symm_apply_coe
    (θ : {c : InvLatticeCon (_root_.OrdinalSum L Lᵒᵈ) // c.IsZeroCon}) :
    ((invConZeroOrderIso L).symm θ : LatticeCon L) = restrictConLeft θ.1.toLatticeCon := rfl

variable (L) in
/-- Canonical order isomorphism $\mathrm{Con}_{\mathbb{BZL}}(L \oplus L^d) \simeq_o
\mathrm{WithTop}(\mathrm{Con}_0(L))$ for any nontrivial bounded lattice `L`. -/
@[expose]
noncomputable def bzConOrderIso [Nontrivial L] :
    BZLatticeCon (_root_.OrdinalSum L Lᵒᵈ) ≃o WithTop {c : LatticeCon L // c.IsZeroCon} :=
  (Antiortholattice.bzLatticeConOrderIso (_root_.OrdinalSum L Lᵒᵈ)).trans
    (OrderIso.withTopCongr (invConZeroOrderIso L).symm)

variable (L) in
/-- Definitional unfolding of `OrdinalSum.bzConOrderIso`. -/
lemma bzConOrderIso_def [Nontrivial L] :
    bzConOrderIso L =
      (Antiortholattice.bzLatticeConOrderIso (_root_.OrdinalSum L Lᵒᵈ)).trans
        (OrderIso.withTopCongr (invConZeroOrderIso L).symm) := rfl

/-- `OrdinalSum.bzConOrderIso` sends $\top$ to $\top$. -/
@[grind =] lemma bzConOrderIso_top [Nontrivial L] : bzConOrderIso L ⊤ = ⊤ := map_top _

/-- The inverse of `OrdinalSum.bzConOrderIso` sends $\top$ to $\top$. -/
@[grind =] lemma bzConOrderIso_symm_top [Nontrivial L] : (bzConOrderIso L).symm ⊤ = ⊤ :=
  map_top _

/-- Evaluation of the inverse of `OrdinalSum.bzConOrderIso` on a coerced $0$-separating lattice
congruence of `L`. -/
@[simp, grind =]
lemma bzConOrderIso_symm_coe [Nontrivial L] (c : {c : LatticeCon L // c.IsZeroCon}) :
    (bzConOrderIso L).symm (c : WithTop {c : LatticeCon L // c.IsZeroCon}) =
      Antiortholattice.bzLatticeConOfIsZeroCon (selfDualCon c.1)
        (isZeroCon_selfDualCon_iff.mpr c.2) := by
  simp [bzConOrderIso, ← OrderIso.withTopCongr_symm]

end OrdinalSum

/-- For any lattice `L` with `⊤`, `#(InvLatticeCon (OrdinalSum L Lᵒᵈ)) = #(LatticeCon L)`. -/
theorem mk_invLatticeCon_ordinalSum_selfDual (L : Type*) [Lattice L] [OrderTop L] :
    #(InvLatticeCon (_root_.OrdinalSum L Lᵒᵈ)) = #(LatticeCon L) :=
  Cardinal.mk_congr (OrdinalSum.invConOrderIso L).symm.toEquiv

/-- For any nontrivial bounded lattice `L`,
`#(BZLatticeCon (OrdinalSum L Lᵒᵈ)) = #{c : LatticeCon L // c.IsZeroCon} + 1`. -/
theorem mk_bzLatticeCon_ordinalSum_selfDual (L : Type*) [Lattice L] [BoundedOrder L]
    [Nontrivial L] :
    #(BZLatticeCon (_root_.OrdinalSum L Lᵒᵈ)) = #{c : LatticeCon L // c.IsZeroCon} + 1 := by
  rw [Cardinal.mk_congr (OrdinalSum.bzConOrderIso L).toEquiv]
  exact Cardinal.mk_option

/-- If `L` is a $0$-regular nontrivial bounded lattice, then the antiortholattice
`OrdinalSum L Lᵒᵈ` is simple (`#(BZLatticeCon (OrdinalSum L Lᵒᵈ)) = 2`). -/
theorem mk_bzLatticeCon_ordinalSum_selfDual_of_isZeroRegular {L : Type*} [Lattice L]
    [BoundedOrder L] [Nontrivial L] (hL : IsZeroRegular L) :
    #(BZLatticeCon (_root_.OrdinalSum L Lᵒᵈ)) = 2 := by
  have instUnique : Unique {c : LatticeCon L // c.IsZeroCon} :=
    { default := ⟨⊥, LatticeCon.isZeroCon_bot⟩
      uniq := fun c ↦ Subtype.ext ((isZeroRegular_iff.mp hL) c.1 c.2) }
  rw [mk_bzLatticeCon_ordinalSum_selfDual, Cardinal.mk_eq_one, one_add_one_eq_two]

end OrdinalSumSelfDualBoundedLattice

section OrdinalSumSelfDualDistribLattice

namespace OrdinalSum

variable {L : Type*} [DistribLattice L] [BoundedOrder L]

/-- If `L` is a bounded distributive lattice, then `OrdinalSum L Lᵒᵈ` is a De Morgan algebra. -/
instance instDeMorganAlgebraSelfDual :
    InvolutionLattice.DeMorganAlgebra (_root_.OrdinalSum L Lᵒᵈ) where
  le_sup_inf x y z := DistribLattice.le_sup_inf x y z

/-- If `L` is a bounded distributive lattice, then `OrdinalSum L Lᵒᵈ` is a Kleene lattice. -/
instance instKleeneLatticeSelfDual : KleeneLattice (_root_.OrdinalSum L Lᵒᵈ) where
  le_sup_inf x y z := DistribLattice.le_sup_inf x y z

end OrdinalSum

end OrdinalSumSelfDualDistribLattice

section SanityChecks

open _root_.Cardinal

-- Non-vacuity and sharpness sanity check on `Bool` and `DeMorganDiamond`.
example :
    IsAntiortholattice (BZBoundedExt Bool) ∧
      BZLattice.brouwer (BZBoundedExt.coe true) = ⊥ ∧
      ¬ InvolutionLattice.IsKleeneRegular (BZBoundedExt DeMorganDiamond) ∧
      IsAntiortholattice (_root_.OrdinalSum Bool Boolᵒᵈ) ∧
      #(BZLatticeCon (_root_.OrdinalSum Bool Boolᵒᵈ)) = 2 := by
  refine ⟨BZBoundedExt.isAntiortholattice, BZBoundedExt.brouwer_coe true, fun h ↦ ?_,
    OrdinalSum.isAntiortholattice_selfDual,
    mk_bzLatticeCon_ordinalSum_selfDual_of_isZeroRegular isZeroRegular_bool⟩
  apply DeMorganDiamond.not_isKleeneRegular
  intro x y
  have hx := h (BZBoundedExt.coe x) (BZBoundedExt.coe y)
  rwa [BZBoundedExt.involution_coe, BZBoundedExt.involution_coe, ← BZBoundedExt.coe_inf,
    ← BZBoundedExt.coe_sup, BZBoundedExt.coe_le_coe] at hx

end SanityChecks

end PaperLib.Order.Lattice

end
